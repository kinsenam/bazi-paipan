#!/usr/bin/env python3
"""八字排盘（单文件零依赖版）：四柱、大运、节气、农历换算。

仅含排盘计算，不含任何命理解释与知识库。只用 Python 标准库，
git clone 后即可运行：

    python3 paipan.py 1990-05-15 10:30

口径（默认，可切换）：
- 真太阳时（经度时差 + 均时差）；--no-true-solar 改按北京时间排日时柱。
- zi23 换日（23:00 起按次日日柱）；--policy 可改 lu2016_candidate
  （晚子时日柱不变、时干按次日）或 midnight_same_stem（0 点换日）。
- 不扣夏令时：时区一律按标准时偏移解析，历史夏令时不扣除。

历法自算，不依赖任何第三方历法库：
- 节气：太阳视黄经公式（VSOP87 截断级数 + 章动 + 光行差）求黄经
  跨越时刻；1901—2100 全量节气与 sxtwl 比对，时刻差 -13～+69 秒；
  出生时刻距交节边界很近时输出会提醒复核。
- 日柱：六十甲子连续推算（锚点 1949-10-01 = 甲子）。
- 农历：朔望公式（Meeus）求朔日 + 中气定月序/闰月（冬至所在月为
  十一月，十三月年份中第一个无中气月为闰月）；朔时刻距北京时间
  零点数分钟内时，农历日期可能与历表差一日，输出会提醒。

带出处：每个结论可回溯到上述公式与口径；带口径：所有开关显式；
带验证：tests/ 内置回归命例，python3 -m unittest 即可自检。

许可证：MIT。
"""

import argparse
import json
import math
import re
import sys
from calendar import monthrange
from datetime import date, datetime, timedelta, timezone
from functools import lru_cache

__all__ = ["convert", "localize", "day_hour", "classify_sex"]

STEMS = "甲乙丙丁戊己庚辛壬癸"
BRANCHES = "子丑寅卯辰巳午未申酉戌亥"
CYCLE = tuple(STEMS[i % 10] + BRANCHES[i % 12] for i in range(60))

# 节气名按冬至起序；序号 i 对应太阳视黄经 (270 + 15*i) % 360。
# 奇数序号为“节”（定月柱），偶数序号为“气/中气”（定农历月序）。
TERM_NAMES = (
    "冬至", "小寒", "大寒", "立春", "雨水", "惊蛰", "春分", "清明",
    "谷雨", "立夏", "小满", "芒种", "夏至", "小暑", "大暑", "立秋",
    "处暑", "白露", "秋分", "寒露", "霜降", "立冬", "小雪", "大雪",
)

CST = timezone(timedelta(hours=8))  # 北京时间参考系（节气/农历定日）
DEFAULT_POLICY = "zi23"
DEFAULT_TIME_BASIS = "true_solar"
_BOUNDARY_ADVISORY_SECONDS = 15 * 60
_BIRTH_CLOCK = re.compile(r"(\d{4})-(\d{2})-(\d{2})[T ](\d{2}):(\d{2})(?::(\d{2}))?", re.ASCII)
_FIXED_OFFSET_ZONE = re.compile(r"^(?:UTC)?([+-])(\d{1,2}):(\d{2})(?::(\d{2}))?$", re.ASCII)

# ---------------------------------------------------------------------------
# 太阳位置（Meeus 低精度公式）：视黄经与均时差
# ---------------------------------------------------------------------------


def _julian_day(u):
    y, m = u.year, u.month
    d = u.day + (u.hour + (u.minute + (u.second + u.microsecond / 1e6) / 60) / 60) / 24
    if m <= 2:
        y -= 1
        m += 12
    a = y // 100
    b = 2 - a + a // 4
    return int(365.25 * (y + 4716)) + int(30.6001 * (m + 1)) + d + b - 1524.5


# VSOP87 地球日心黄经截断级数（Meeus《天文算法》附录 III 公开系数）：
# L = (Σ A·cos(B + C·T) + T·Σ A1·cos(B1 + C1·T)) / 10^8 弧度，
# T 为自 J2000 起的儒略千年数（TT）。截断精度约角秒级，
# 1901—2100 全量节气与 sxtwl 比对差 -13～+69 秒（见 README 验证说明）。
_VSOP_L0 = (
    (175347046, 0.0, 0.0), (3341656, 4.6692568, 6283.07585),
    (34894, 4.6261, 12566.1517), (3497, 2.7441, 5753.3849),
    (3418, 2.8289, 3.5231), (3136, 3.6277, 77713.7715),
    (2676, 4.4181, 7860.4194), (2343, 6.1352, 3930.2097),
    (1320, 0.7425, 11506.7698), (1273, 2.0371, 529.6910),
    (1199, 1.1096, 1577.3435), (990, 5.233, 5884.927),
    (902, 2.045, 26.298), (857, 3.508, 398.149),
    (780, 1.179, 5223.694), (753, 2.533, 5507.553),
    (505, 4.583, 18849.228), (492, 4.205, 775.523),
    (357, 2.92, 0.067), (317, 5.849, 11790.629),
    (284, 1.899, 796.298), (271, 0.315, 10977.079),
    (243, 0.345, 5486.778), (206, 4.806, 2544.314),
    (205, 1.869, 5573.143), (202, 2.445, 6069.777),
    (156, 0.833, 213.299), (132, 3.411, 2942.463),
    (129, 1.083, 20.775), (126, 0.645, 0.98),
    (115, 0.636, 4694.003), (103, 0.976, 15720.839),
    (102, 4.267, 7.114), (99, 6.21, 2146.17),
    (98, 0.68, 155.42), (86, 5.98, 161000.69),
    (85, 1.3, 6275.96), (85, 3.67, 71430.7),
    (80, 1.81, 17260.15), (79, 3.04, 12036.46),
    (75, 1.76, 5088.63), (74, 3.5, 3154.69),
    (74, 4.68, 801.82), (70, 0.83, 9437.76),
    (62, 3.98, 8827.39), (61, 1.82, 7084.9),
    (57, 2.78, 6286.6), (56, 4.39, 14143.5),
    (56, 3.47, 6279.55), (52, 0.19, 12139.55),
    (52, 1.33, 1748.02), (51, 0.28, 5856.48),
    (49, 0.49, 1194.45), (41, 5.37, 8429.24),
    (41, 2.4, 19651.05), (39, 6.17, 10447.39),
    (37, 6.04, 10213.29), (37, 2.57, 1059.38),
    (36, 1.71, 2352.87), (36, 1.78, 6812.77),
    (33, 0.59, 17789.85), (30, 0.44, 83996.85),
    (30, 2.74, 1349.87), (25, 3.16, 4690.48),
)
_VSOP_L1 = (
    (628331966747, 0.0, 0.0), (206059, 2.678235, 6283.07585),
    (4303, 2.6351, 12566.1517), (425, 1.59, 3.523),
    (119, 5.796, 26.298), (109, 2.966, 1577.344),
    (93, 2.59, 18849.23), (72, 1.14, 529.69),
    (68, 1.87, 398.15), (67, 4.41, 5507.55),
    (59, 2.89, 5223.69), (56, 2.17, 155.42),
    (45, 0.4, 796.3), (36, 0.47, 775.52),
    (29, 2.65, 7.11), (21, 5.34, 0.98),
    (19, 1.85, 5486.78), (17, 4.97, 213.3),
    (17, 2.99, 2942.46), (16, 0.03, 20.78),
    (16, 1.43, 4694.0), (15, 1.21, 553.57),
    (12, 2.83, 6069.78),
)


def sun_apparent_longitude(u):
    """太阳视黄经（度，0-360）。u 为带时区的 UTC 时间。

    地球日心黄经（VSOP87 截断级数）+180° 得太阳地心黄经，
    再加章动（主项）与光行差得视黄经。
    """
    jd_tt = _julian_day(u) + _delta_t_seconds(u.year) / 86400
    tau = (jd_tt - 2451545.0) / 365250  # 儒略千年
    l_rad = (
        sum(a * math.cos(b + c * tau) for a, b, c in _VSOP_L0)
        + tau * sum(a * math.cos(b + c * tau) for a, b, c in _VSOP_L1)
    ) / 1e8
    lon = math.degrees(l_rad) + 180.0
    t = (jd_tt - 2451545.0) / 36525  # 儒略世纪
    omega = math.radians(125.04452 - 1934.136261 * t)
    mean_sun = math.radians(280.4665 + 36000.7698 * t)
    mean_moon = math.radians(218.3165 + 481267.8813 * t)
    nutation_arcsec = (
        -17.20 * math.sin(omega) - 1.32 * math.sin(2 * mean_sun)
        - 0.23 * math.sin(2 * mean_moon) + 0.21 * math.sin(2 * omega)
    )
    # 日地距离近似（AU），仅用于光行差 -20.4898"/R
    m_anom = math.radians(357.52911 + 35999.05029 * t)
    radius = 1.000001018 * (1 - 0.01670862 ** 2) / (1 + 0.01670862 * math.cos(m_anom))
    apparent = lon + (nutation_arcsec - 20.4898 / radius) / 3600
    return apparent % 360


def equation_of_time_seconds(u):
    """均时差（秒，真太阳时 - 平太阳时）。u 为带时区的 UTC 时间。"""
    jd = _julian_day(u)
    t = (jd - 2451545.0) / 36525
    l0 = (280.46646 + t * (36000.76983 + 0.0003032 * t)) % 360
    lon = sun_apparent_longitude(u)
    eps0 = 23 + (26 + (21.448 - t * (46.815 + t * (0.00059 - t * 0.001813))) / 60) / 60
    omega = 125.04 - 1934.136 * t
    eps = eps0 + 0.00256 * math.cos(math.radians(omega))
    lonr, epsr = math.radians(lon), math.radians(eps)
    alpha = math.degrees(math.atan2(math.cos(epsr) * math.sin(lonr), math.cos(lonr))) % 360
    dpsi = -0.00478 * math.sin(math.radians(omega))
    e_deg = (l0 - 0.0057183 - alpha + dpsi * math.cos(epsr) + 180) % 360 - 180
    return e_deg * 240


def _longitude_crossing(target_lon, approx_utc):
    """太阳视黄经跨越 target_lon 的 UTC 时刻（approx_utc 为数日内的近似）。"""

    def diff(u):
        return (sun_apparent_longitude(u) - target_lon + 180) % 360 - 180

    span = timedelta(days=4)
    for _ in range(4):
        lo, hi = approx_utc - span, approx_utc + span
        if diff(lo) < 0 < diff(hi):
            break
        span *= 2
    else:
        raise ValueError("节气交界求解失败")
    for _ in range(60):
        mid = lo + (hi - lo) / 2
        if diff(mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo + (hi - lo) / 2


def _term_name(longitude):
    idx = round(((longitude - 270) % 360) / 15) % 24
    return TERM_NAMES[idx]


def _jie_around(beijing):
    """出生时刻（北京时间，带时区）前后最近的两个“节”。

    节的黄经为 15° 的奇数倍（285 小寒、315 立春、345 惊蛰、15 清明……）。
    返回 (previous, next)，每项 {"name", "longitude", "time"(CST aware)}。
    """
    u = beijing.astimezone(timezone.utc)
    lon_now = sun_apparent_longitude(u)
    prev_lon = (15 + 30 * math.floor(((lon_now - 15) % 360) / 30)) % 360

    def crossing_at(lon, days_offset):
        approx = u + timedelta(days=days_offset)
        return _longitude_crossing(lon, approx).astimezone(CST)

    days_back = ((lon_now - prev_lon) % 360) / 0.9856
    prev_time = crossing_at(prev_lon, -days_back)
    if prev_time > beijing:  # 近似误差跨界时退一节
        prev_lon = (prev_lon - 30) % 360
        prev_time = crossing_at(prev_lon, -days_back - 30)
    next_lon = (prev_lon + 30) % 360
    days_fwd = ((next_lon - lon_now) % 360) / 0.9856
    next_time = crossing_at(next_lon, days_fwd)
    if next_time <= beijing:
        next_lon = (next_lon + 30) % 360
        next_time = crossing_at(next_lon, days_fwd + 30)
    return (
        {"name": _term_name(prev_lon), "longitude": prev_lon, "time": prev_time},
        {"name": _term_name(next_lon), "longitude": next_lon, "time": next_time},
    )


def _year_month_pillars(prev_jie):
    """由上一节推年柱/月柱：立春换年，节定月（寅月起序）。"""
    idx = TERM_NAMES.index(prev_jie["name"])  # 奇数：1 小寒 … 23 大雪
    ordinal = ((idx - 3) % 24) // 2  # 0=寅月（立春）… 11=丑月（小寒）
    stamp = prev_jie["time"]
    yy = stamp.year - 1 if idx == 1 else stamp.year
    yg = (yy - 4) % 10
    year = STEMS[yg] + BRANCHES[(yy - 4) % 12]
    month = STEMS[(2 * yg + 2 + ordinal) % 10] + BRANCHES[(2 + ordinal) % 12]
    return year, month


# ---------------------------------------------------------------------------
# 日柱与时柱
# ---------------------------------------------------------------------------

_DAY_ANCHOR_ORDINAL = date(1949, 10, 1).toordinal()  # 甲子日


def day_pillar(day):
    """公历日期的日柱干支（六十甲子连续推算）。"""
    return CYCLE[(day.toordinal() - _DAY_ANCHOR_ORDINAL) % 60]


def day_hour(day_gz, hour, policy=DEFAULT_POLICY):
    """由日柱与小时（0-23）推日/时柱，含晚子时换日口径。"""
    if day_gz not in CYCLE or type(hour) is not int or not 0 <= hour <= 23:
        raise ValueError("无效日柱或小时")
    if policy not in ("lu2016_candidate", "zi23", "midnight_same_stem"):
        raise ValueError("未知换日规则")
    g, z = STEMS.index(day_gz[0]), BRANCHES.index(day_gz[1])
    late = hour == 23
    branch = ((hour + 1) // 2) % 12
    hg = (g + int(late and policy != "midnight_same_stem")) % 10
    if late and policy == "zi23":
        day_gz = STEMS[(g + 1) % 10] + BRANCHES[(z + 1) % 12]
    return day_gz, STEMS[(2 * hg + branch) % 10] + BRANCHES[branch]


def _hour_index(hour):
    return int((hour + 1) // 2) + 1


# ---------------------------------------------------------------------------
# 农历（朔望公式 + 中气定月序）
# ---------------------------------------------------------------------------

# ΔT（TT-UTC，秒）粗略锚点插值，仅影响朔时刻的分钟级精度。
_DT_ANCHORS = (
    (1645, 60), (1700, 9), (1800, 13), (1850, 7), (1900, -3), (1920, 21),
    (1950, 29), (1970, 40), (2000, 64), (2020, 69), (2050, 93), (2100, 180),
)


def _delta_t_seconds(year):
    pts = _DT_ANCHORS
    if year <= pts[0][0]:
        return float(pts[0][1])
    for (y0, v0), (y1, v1) in zip(pts, pts[1:]):
        if y0 <= year <= y1:
            return v0 + (v1 - v0) * (year - y0) / (y1 - y0)
    return float(pts[-1][1])


def _new_moon_utc(k):
    """第 k 个朔的 UTC 时刻（Meeus 第 49 章，k=0 对应 2000-01-06 朔）。"""
    t = k / 1236.85
    jde = (
        2451550.09766 + 29.530588861 * k + 0.00015437 * t * t
        - 0.000000150 * t ** 3 + 0.00000000073 * t ** 4
    )
    e = 1 - 0.002516 * t - 0.0000074 * t * t
    m = math.radians(2.5534 + 29.10535670 * k - 0.0000014 * t * t - 0.00000011 * t ** 3)
    mp = math.radians(
        201.5643 + 385.81693528 * k + 0.0107582 * t * t
        + 0.00001238 * t ** 3 - 0.000000058 * t ** 4
    )
    f = math.radians(
        160.7108 + 390.67050284 * k - 0.0016118 * t * t
        - 0.00000227 * t ** 3 + 0.000000011 * t ** 4
    )
    omega = math.radians(124.7746 - 1.56375588 * k + 0.0020672 * t * t + 0.00000215 * t ** 3)
    s = math.sin
    jde += (
        -0.40720 * s(mp) + 0.17241 * e * s(m) + 0.01608 * s(2 * mp)
        + 0.01039 * s(2 * f) + 0.00739 * e * s(mp - m) - 0.00514 * e * s(mp + m)
        + 0.00208 * e * e * s(2 * m) - 0.00111 * s(mp - 2 * f)
        - 0.00057 * s(mp + 2 * f) + 0.00056 * e * s(2 * mp + m)
        - 0.00042 * s(3 * mp) + 0.00042 * e * s(m + 2 * f)
        + 0.00038 * e * s(m - 2 * f) - 0.00024 * e * s(2 * mp - m)
        - 0.00017 * s(omega) - 0.00007 * s(mp + 2 * m)
        + 0.00004 * s(2 * mp - 2 * f) + 0.00004 * s(3 * m)
        + 0.00003 * s(mp + m - 2 * f) + 0.00003 * s(2 * mp + 2 * f)
        - 0.00003 * s(mp + m + 2 * f) + 0.00003 * s(mp - m + 2 * f)
        - 0.00002 * s(mp - m - 2 * f) - 0.00002 * s(3 * mp + m)
        + 0.00002 * s(4 * mp)
    )
    unix = (jde - 2440587.5) * 86400
    utc = datetime(1970, 1, 1, tzinfo=timezone.utc) + timedelta(seconds=unix)
    return utc - timedelta(seconds=_delta_t_seconds(utc.year))


def _new_moon_cst_date(k):
    return _new_moon_utc(k).astimezone(CST).date()


def _dongzhi_cst(year):
    approx = datetime(year, 12, 21, 4, tzinfo=timezone.utc)
    return _longitude_crossing(270, approx).astimezone(CST)


# 中气近似日期（月, 日, 黄经, 年偏移），用于求中气所在北京时间日期。
_ZHONGQI_APPROX = (
    (12, 21, 270, 0), (1, 20, 300, 1), (2, 19, 330, 1), (3, 20, 0, 1),
    (4, 20, 30, 1), (5, 21, 60, 1), (6, 21, 90, 1), (7, 23, 120, 1),
    (8, 23, 150, 1), (9, 23, 180, 1), (10, 23, 210, 1), (11, 22, 240, 1),
    (12, 21, 270, 1),
)


@lru_cache(maxsize=None)
def _lunar_sequence(year):
    """农历 year 年十一月起至次年十一月前的月份序列。

    每项 (lunar_year, month, leap, start_date, end_date_exclusive)。
    冬至所在月为十一月；两十一月间有 13 个月时，第一个无中气月为闰月。
    """
    w0, w1 = _dongzhi_cst(year), _dongzhi_cst(year + 1)

    def month_start_k(w):
        k = round((_julian_day(w.astimezone(timezone.utc)) - 2451550.09766) / 29.530588861)
        while _new_moon_cst_date(k) > w.date():
            k -= 1
        while _new_moon_cst_date(k + 1) <= w.date():
            k += 1
        return k

    k0, k1 = month_start_k(w0), month_start_k(w1)
    starts = [_new_moon_cst_date(k) for k in range(k0, k1 + 1)]
    count = k1 - k0
    numbers = [11, 12, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    leap_at = None
    if count == 13:
        zhongqi_dates = []
        for mo, dy, lon, yoff in _ZHONGQI_APPROX:
            approx = datetime(year + yoff, mo, dy, 4, tzinfo=timezone.utc)
            zhongqi_dates.append(_longitude_crossing(lon, approx).astimezone(CST).date())
        for i in range(count):
            if not any(starts[i] <= z < starts[i + 1] for z in zhongqi_dates):
                leap_at = i
                break
        if leap_at is None:
            raise ValueError("农历闰月判定失败")
        numbers = numbers[:leap_at] + [numbers[leap_at - 1]] + numbers[leap_at:]
    rows = []
    for i in range(count):
        num = numbers[i]
        rows.append((
            year if num in (11, 12) else year + 1,
            num,
            i == leap_at,
            starts[i],
            starts[i + 1],
        ))
    return tuple(rows)


def lunar_label(day):
    """公历日期对应的农历 {year, month, day, leap}。"""
    for y in (day.year - 1, day.year):
        for ly, mo, leap, start, end in _lunar_sequence(y):
            if start <= day < end:
                return {"year": ly, "month": mo, "day": (day - start).days + 1, "leap": leap}
    raise ValueError("农历换算失败")


def _lunar_to_civil(fields, leap):
    y, mo, dy, h, mi, sec = fields
    if not (1 <= mo <= 12 and 1 <= dy <= 30 and 0 <= h <= 23 and 0 <= mi <= 59 and 0 <= sec <= 59):
        raise ValueError("农历日期或时间超出范围")
    for seq_year in (y - 1, y):
        for ly, m, lp, start, end in _lunar_sequence(seq_year):
            if ly == y and m == mo and lp == leap:
                if dy > (end - start).days:
                    raise ValueError("农历日期不合法：该月天数不足")
                d = start + timedelta(days=dy - 1)
                return datetime(d.year, d.month, d.day, h, mi, sec)
    raise ValueError("农历日期或闰月不合法")


def _lunar_near_midnight(day):
    """该日所在农历月的朔时刻是否距北京时间零点 15 分钟内（日期可能差一日）。"""
    label = lunar_label(day)
    start = day - timedelta(days=label["day"] - 1)
    k = round((_julian_day(datetime(start.year, start.month, start.day, tzinfo=timezone.utc))
               - 2451550.09766) / 29.530588861)
    for kk in (k - 1, k, k + 1):
        cst = _new_moon_utc(kk).astimezone(CST)
        if cst.date() == start:
            secs = cst.hour * 3600 + cst.minute * 60 + cst.second
            return min(secs, 86400 - secs) <= 900
    return False


# ---------------------------------------------------------------------------
# 时区（标准时偏移，不扣夏令时）
# ---------------------------------------------------------------------------


def _resolve_zone(zone, longitude=None):
    if not isinstance(zone, str):
        raise ValueError("无效时区")
    if zone == "LMT":
        valid = (
            type(longitude) in (int, float)
            and math.isfinite(float(longitude))
            and -180 <= float(longitude) <= 180
        )
        if not valid:
            raise ValueError("LMT 模式必须提供有效经度（-180 至 180）")
        return timezone(timedelta(seconds=round(float(longitude) * 240.0)))
    match = _FIXED_OFFSET_ZONE.fullmatch(zone)
    if match:
        sign_str, hh_str, mm_str, ss_str = match.groups()
        hh, mm, ss = int(hh_str), int(mm_str), int(ss_str or "0")
        total = hh * 3600 + mm * 60 + ss
        if mm >= 60 or ss >= 60 or total > 14 * 3600:
            raise ValueError("无效时区")
        return timezone(timedelta(seconds=total if sign_str == "+" else -total))
    try:
        from zoneinfo import ZoneInfo, ZoneInfoNotFoundError
    except ImportError as exc:  # Python < 3.9
        raise ValueError("无效时区") from exc
    try:
        return ZoneInfo(zone)
    except (ZoneInfoNotFoundError, TypeError) as exc:
        raise ValueError(
            "无效时区（或本机缺时区数据，可改用固定偏移如 +08:00）"
        ) from exc


def _standard_timezone(zone, dt, *, longitude=None):
    """时区的标准时（非夏令时）偏移：永不扣除夏令时。"""
    tz = _resolve_zone(zone, longitude=longitude)
    if isinstance(tz, timezone):
        return tz
    probe = dt.replace(tzinfo=tz, fold=1)
    raw_offset = probe.utcoffset()
    raw_dst = probe.dst() or timedelta(0)
    return timezone(raw_offset - raw_dst)


def localize(dt, zone, fold=None, *, longitude=None):
    """当地钟表时间 -> UTC（按标准时偏移，不扣夏令时）。"""
    if dt.tzinfo is not None:
        raise ValueError("输入当地钟表时间，不带时区偏移")
    if fold is not None and (type(fold) is not int or fold not in (0, 1)):
        raise ValueError("fold 必须为 0 或 1")
    std_tz = _standard_timezone(zone, dt, longitude=longitude)
    return dt.replace(tzinfo=std_tz).astimezone(timezone.utc)


# ---------------------------------------------------------------------------
# 大运
# ---------------------------------------------------------------------------

_PERIOD_YEARS = 10
_AGE_SCALE = 360 / 3  # 三日一年：象征日 360/年，参考 3 日/年


def classify_sex(year_pillar, sex):
    if sex is None:
        return None
    if sex not in ("男", "女") or year_pillar not in CYCLE:
        raise ValueError("性别或年柱不合法")
    polarity = "阳" if year_pillar[0] in "甲丙戊庚壬" else "阴"
    kind = polarity + sex
    forward = kind in ("阳男", "阴女")
    return {
        "type": kind,
        "year_polarity": polarity,
        "luck_direction": "顺行" if forward else "逆行",
    }


def _add_months(dt, months):
    y, m = divmod(dt.year * 12 + dt.month - 1 + months, 12)
    m += 1
    return dt.replace(year=y, month=m, day=min(dt.day, monthrange(y, m)[1]))


def _symbolic_age(seconds):
    if type(seconds) not in (int, float) or not math.isfinite(seconds) or seconds < 0:
        raise ValueError("起运时间差必须为非负有限数值")
    total = round(seconds * _AGE_SCALE)
    days, rem = divmod(total, 86400)
    years, days = divmod(days, 360)
    months, days = divmod(days, 30)
    hours, rem = divmod(rem, 3600)
    minutes, secs = divmod(rem, 60)
    return dict(years=years, months=months, days=days, hours=hours, minutes=minutes, seconds=secs)


def _civil_date_from_age(local, age):
    return _add_months(local, age["years"] * 12 + age["months"]) + timedelta(
        days=age["days"], hours=age["hours"], minutes=age["minutes"], seconds=age["seconds"]
    )


def _luck_periods(first, month_pillar, forward, count):
    index = CYCLE.index(month_pillar)
    rows = []
    for i in range(count):
        a = _add_months(first, 12 * _PERIOD_YEARS * i)
        b = _add_months(first, 12 * _PERIOD_YEARS * (i + 1))
        mid = _add_months(first, 12 * (_PERIOD_YEARS * i + _PERIOD_YEARS // 2))
        pillar = CYCLE[(index + (i + 1) * (1 if forward else -1)) % 60]
        rows.append({
            "index": i + 1,
            "pillar": pillar,
            "start_local_estimate": a.isoformat(),
            "midpoint_local_estimate": mid.isoformat(),
            "end_local_exclusive_estimate": b.isoformat(),
            "phases": [
                {"start_local_estimate": a.isoformat(),
                 "end_local_exclusive_estimate": mid.isoformat(),
                 "focus_candidate": "天干", "whole_pillar": pillar},
                {"start_local_estimate": mid.isoformat(),
                 "end_local_exclusive_estimate": b.isoformat(),
                 "focus_candidate": "地支", "whole_pillar": pillar},
            ],
            "month_branch_opposition": (BRANCHES.index(pillar[1]) - BRANCHES.index(month_pillar[1])) % 12 == 6,
        })
    return rows


def _calculate_luck(birth_local, birth_utc, month_pillar, classification, prev_jie, next_jie, count=10):
    if classification is None:
        return None
    direction = classification["luck_direction"]
    forward = direction == "顺行"
    edge = next_jie if forward else prev_jie
    delta = (edge["time"] - birth_utc).total_seconds() * (1 if forward else -1)
    age = _symbolic_age(delta)
    local = datetime.fromisoformat(birth_local)
    first = _civil_date_from_age(local, age)
    return {
        "status": "candidate_date_convention",
        "direction": direction,
        "reference_jie": edge["name"],
        "reference_time": edge["time"].isoformat(),
        "elapsed_seconds": delta,
        "age": age,
        "first_start_local_estimate": first.isoformat(),
        "periods": _luck_periods(first, month_pillar, forward, count),
        "algorithm_id": "LUCK-v1",
        "rule": "三日一年，顺取下一节，逆取上一节，每柱十年",
        "phase_note": "前后五年为条件性侧重；刑冲会合及上下作用仍须干支统观",
        "date_convention_id": "DY14-civil-months-v1",
        "date_convention": "按出生地民用日期加整数年/月（月底截断）再加日时；"
        "月底、闰年及夏令时歧义为工程约定",
        "birth_time_sensitivity": {
            "symbolic_seconds_per_birth_second": _AGE_SCALE,
            "symbolic_hours_per_birth_minute": _AGE_SCALE / 60,
            "note": "出生钟表时间误差对起运年龄的比例影响，不是交运日期实际误差范围",
        },
        "precision_note": "交节时刻为太阳黄经公式自算（与 sxtwl 比对差 -13～+69 秒），经比例放大120倍，"
        "起运日期和时刻为候选估计",
    }


# ---------------------------------------------------------------------------
# 主入口 convert
# ---------------------------------------------------------------------------


def _validate_birth_format(birth):
    match = _BIRTH_CLOCK.fullmatch(birth) if isinstance(birth, str) else None
    if not match:
        raise ValueError("请输入完整出生日期和时间 YYYY-MM-DD HH:MM[:SS]")
    return tuple(int(field or "0") for field in match.groups())


def _civil_inputs(birth, longitude, calendar, leap, allow_historical_pre1901=False):
    if type(longitude) not in (int, float):
        raise ValueError("经度必须为数字")
    longitude = float(longitude)
    if type(leap) is not bool:
        raise ValueError("闰月选项必须为布尔值")
    if type(allow_historical_pre1901) is not bool:
        raise ValueError("allow_historical_pre1901 必须为布尔值")
    fields = _validate_birth_format(birth)
    if not math.isfinite(longitude) or not -180 <= longitude <= 180:
        raise ValueError("经度必须在 -180 至 180 之间，东经为正")
    if calendar == "lunar":
        dt = _lunar_to_civil(fields, leap)
    elif calendar == "solar" and not leap:
        dt = datetime.fromisoformat(birth)
    else:
        raise ValueError("无效历法或闰月参数")
    if dt.tzinfo is not None:
        raise ValueError("出生时间不得附带偏移")
    if allow_historical_pre1901:
        if not 1645 <= dt.year <= 2100:
            raise ValueError("历史定气候选模式支持范围 1645—2100（1645年前为平气历法，不自动换算）")
    elif not 1901 <= dt.year <= 2100:
        raise ValueError("支持范围 1901—2100")
    return dt, longitude


def _solar_clock(u, longitude):
    eq = equation_of_time_seconds(u)
    mean = u.replace(tzinfo=None) + timedelta(minutes=4 * longitude)
    apparent = mean + timedelta(seconds=eq)
    return mean, apparent, eq


def _pillars(beijing, effective_clock, policy):
    prev_jie, next_jie = _jie_around(beijing)
    year, month = _year_month_pillars(prev_jie)
    raw_day = day_pillar(effective_clock.date())
    day, hour = day_hour(raw_day, effective_clock.hour, policy)
    return [year, month, day, hour], prev_jie, next_jie


def _boundary_info(effective_clock, beijing, prev_jie, next_jie):
    midnight = effective_clock.replace(hour=0, minute=0, second=0, microsecond=0)
    elapsed = (effective_clock - midnight).total_seconds()
    hour_distance = min(abs(elapsed - h * 3600) for h in (0, 1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 24))
    jie_distance = min(abs((beijing - e["time"]).total_seconds()) for e in (prev_jie, next_jie))
    return {
        "nearest_hour_boundary_seconds": hour_distance,
        "nearest_jie_boundary_seconds": jie_distance,
        "advisory_threshold_seconds": 120,
        "near_boundary": min(hour_distance, jie_distance) <= 120,
    }


def _boundary_advisory(u, effective_clock, longitude, policy, pillars, *, time_basis):
    elapsed = (
        effective_clock - effective_clock.replace(hour=0, minute=0, second=0, microsecond=0)
    ).total_seconds()
    nearest = min(range(1, 24, 2), key=lambda hour: abs(elapsed - hour * 3600))
    delta = nearest * 3600 - elapsed
    near = abs(delta) <= _BOUNDARY_ADVISORY_SECONDS
    late = effective_clock.hour == 23
    reasons = []
    if near:
        reasons.append("near_odd_hour_boundary")
    if late:
        reasons.append("late_zi")
    result = {
        "needs_verification": bool(reasons),
        "reason_codes": reasons,
        "threshold_seconds": _BOUNDARY_ADVISORY_SECONDS,
        "nearest_odd_hour": nearest,
        "distance_seconds": round(abs(delta), 6),
        "alternatives": [],
    }
    if not reasons:
        return result

    def add(reason, other_policy, instant, ref_clock, other):
        if other != pillars and not any(x["pillars"] == other for x in result["alternatives"]):
            if time_basis == "beijing":
                _, ref_true_solar, _ = _solar_clock(instant, longitude)
            else:
                ref_true_solar = ref_clock
            result["alternatives"].append({
                "reason": reason,
                "policy": other_policy,
                "time_basis": time_basis,
                "reference_utc": instant.isoformat(),
                "reference_effective_clock": ref_clock.isoformat(),
                "reference_true_solar": ref_true_solar.isoformat(),
                "pillars": other,
            })

    if late:
        for other_policy in ("zi23", "lu2016_candidate"):
            if other_policy != policy:
                other, _, _ = _pillars(u.astimezone(CST), effective_clock, other_policy)
                add("alternate_day_change_policy", other_policy, u, effective_clock, other)
    if near:
        other_u = u + timedelta(seconds=delta + (2 if delta > 0 else -2))
        if time_basis == "beijing":
            other_clock = other_u.astimezone(CST).replace(tzinfo=None)
        else:
            _, other_clock, _ = _solar_clock(other_u, longitude)
        other, _, _ = _pillars(other_u.astimezone(CST), other_clock, policy)
        add("adjacent_hour", policy, other_u, other_clock, other)
    return result


def convert(
    birth,
    zone,
    longitude,
    *,
    calendar="solar",
    leap=False,
    fold=None,
    policy=DEFAULT_POLICY,
    time_basis=DEFAULT_TIME_BASIS,
    sex=None,
    allow_historical_pre1901=False,
):
    """出生时间转四柱/大运。

    birth: "YYYY-MM-DD HH:MM[:SS]"（当地钟表时间；calendar="lunar" 时为农历）
    zone: IANA 时区名、固定偏移（如 "+08:00"）或 "LMT"（地方平太阳时）
    longitude: 出生地经度（东经正），用于真太阳时
    policy: 换日口径 zi23（默认）/ lu2016_candidate / midnight_same_stem
    time_basis: true_solar（默认）/ beijing
    sex: "男"/"女"，给出时计算大运
    """
    if time_basis not in ("true_solar", "beijing"):
        raise ValueError("未知时间口径（仅支持 true_solar 或 beijing）")
    dt, longitude = _civil_inputs(
        birth, longitude, calendar, leap,
        allow_historical_pre1901=allow_historical_pre1901,
    )
    historical_pre1901 = dt.year < 1901
    is_lmt = zone == "LMT"
    std_tz = _standard_timezone(zone, dt, longitude=longitude)
    u = localize(dt, zone, fold, longitude=longitude)
    mean, apparent, eq = _solar_clock(u, longitude)
    beijing = u.astimezone(CST)
    effective_clock = apparent if time_basis == "true_solar" else beijing.replace(tzinfo=None)
    pillars, prev_jie, next_jie = _pillars(beijing, effective_clock, policy)
    year, month, _, hour = pillars

    clock_day, clock_hour = day_hour(day_pillar(dt.date()), dt.hour, policy)
    civil_clock_pillars = [year, month, clock_day, clock_hour]
    if time_basis == "true_solar":
        true_solar_pillars = list(pillars)
    else:
        ts_day, ts_hour = day_hour(day_pillar(apparent.date()), apparent.hour, policy)
        true_solar_pillars = [year, month, ts_day, ts_hour]
    day_split = true_solar_pillars[2] != civil_clock_pillars[2]
    hour_split = true_solar_pillars[3] != civil_clock_pillars[3]

    civil_lunar = lunar_label(dt.date())
    local_aware = u.astimezone(std_tz)
    boundary = _boundary_info(effective_clock, beijing, prev_jie, next_jie)
    boundary_advisory = _boundary_advisory(
        u, effective_clock, longitude, policy, pillars, time_basis=time_basis
    )

    warnings = []
    if historical_pre1901:
        warnings.append(
            "历史模式（1645—1900）：节气为太阳黄经公式自算，ΔT 与历法沿革未经逐日验收，"
            "交节与农历日期仅供参考"
        )
    else:
        warnings.append(
            "单引擎自算：节气交界为太阳视黄经公式求解（1901—2100 与 sxtwl 全量比对差 -13～+69 秒），"
            "农历为朔望公式+中气定月；临界时刻请复核"
        )
    warnings.append("早晚子时规则已核对2016教材表2.5、2.6；临界时间应复核实际出生经度和记录精度")
    if is_lmt:
        warnings.append("输入时间按地方平太阳时（LMT）解析，真太阳时仅叠加均时差，不重复扣除经度时差")
    if _lunar_near_midnight(dt.date()):
        warnings.append("本月朔时刻距北京时间零点15分钟内，农历日期可能与历表差一日")
    if boundary["near_boundary"]:
        warnings.append("距时辰或交节边界不超过120秒，请核实出生时间及实际经度；此阈值是提醒而非误差保证")
    if dt.date() != effective_clock.date():
        label = "真太阳时" if time_basis == "true_solar" else "北京时间"
        warnings.append(f"{label}与当地钟表日期不同，日柱按{label}日期及所选换日规则计算")
    if hour_split or day_split:
        if time_basis == "true_solar":
            warnings.append(
                f"跨时辰/跨日边界提示：真太阳时四柱为{' '.join(true_solar_pillars)}，"
                f"当地钟表时四柱为{' '.join(civil_clock_pillars)}；建议结合前事复核时辰"
            )
        else:
            warnings.append(
                f"跨时辰/跨日边界提示：当前按北京时间排盘为{' '.join(pillars)}，"
                f"真太阳时四柱为{' '.join(true_solar_pillars)}，"
                f"当地钟表时四柱为{' '.join(civil_clock_pillars)}；建议结合前事复核时辰"
            )

    classification = classify_sex(year, sex)
    jie_info = {
        "previous": {"name": prev_jie["name"], "time": prev_jie["time"].isoformat()},
        "next": {"name": next_jie["name"], "time": next_jie["time"].isoformat()},
    }
    return {
        "status": "historical_pre1901_unverified" if historical_pre1901 else "candidate_unvalidated",
        "input": birth,
        "calendar": calendar,
        "civil_lunar": civil_lunar,
        "local_with_offset": local_aware.isoformat(),
        "utc_offset_seconds": local_aware.utcoffset().total_seconds(),
        "dst_seconds": 0.0,
        "fold": 0,
        "boundary": boundary,
        "boundary_advisory": boundary_advisory,
        "local": dt.isoformat(),
        "zone": zone,
        "longitude": longitude,
        "utc": u.isoformat(),
        "beijing_reference": beijing.isoformat(),
        "mean_solar": mean.isoformat(),
        "true_solar": apparent.isoformat(),
        "time_basis": time_basis,
        "effective_clock": effective_clock.isoformat(),
        "equation_seconds": eq,
        "policy": policy,
        "period": "早子时" if effective_clock.hour == 0 else "晚子时" if effective_clock.hour == 23 else hour[1] + "时",
        "period_number": _hour_index(effective_clock.hour),
        "sexagenary_numbers": [CYCLE.index(p) + 1 for p in pillars],
        "pillars": pillars,
        "true_solar_pillars": true_solar_pillars,
        "civil_clock_pillars": civil_clock_pillars,
        "clock_vs_true_solar_day_split": day_split,
        "clock_vs_true_solar_hour_split": hour_split,
        "sex": sex,
        "命局分类": classification,
        "jie": jie_info,
        "luck": _calculate_luck(dt.isoformat(), u, month, classification, prev_jie, next_jie),
        "warnings": warnings,
    }


# ---------------------------------------------------------------------------
# 命令行
# ---------------------------------------------------------------------------


def _format_result(r):
    lines = []
    lines.append("四柱：" + " ".join(r["pillars"]))
    lines.append(
        f"农历：{r['civil_lunar']['year']}年"
        f"{'闰' if r['civil_lunar']['leap'] else ''}{r['civil_lunar']['month']}月"
        f"{r['civil_lunar']['day']}日"
    )
    lines.append(
        f"真太阳时：{r['true_solar'][:19].replace('T', ' ')}"
        f"（均时差 {r['equation_seconds']:+.0f} 秒，经度 {r['longitude']}）"
    )
    basis = "真太阳时" if r["time_basis"] == "true_solar" else "北京时间"
    lines.append(f"口径：{basis} / {r['policy']} 换日 / 不扣夏令时 / 时区 {r['zone']}")
    lines.append(
        f"上一节：{r['jie']['previous']['name']} {r['jie']['previous']['time'][:16].replace('T', ' ')}"
        f"；下一节：{r['jie']['next']['name']} {r['jie']['next']['time'][:16].replace('T', ' ')}"
    )
    luck = r["luck"]
    if luck:
        age = luck["age"]
        lines.append(
            f"大运（{r['命局分类']['type']}{luck['direction']}，"
            f"{age['years']}岁{age['months']}月{age['days']}日起运）："
        )
        for p in luck["periods"]:
            lines.append(f"  {p['pillar']}  {p['start_local_estimate'][:10]} 起")
    else:
        lines.append("大运：未指定性别（--sex 男/女）")
    for w in r["warnings"]:
        lines.append("注意：" + w)
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="八字排盘（单文件零依赖）：四柱、大运、节气。仅排盘，不含解释。"
    )
    parser.add_argument("date", help="出生日期 YYYY-MM-DD")
    parser.add_argument("time", help="出生时间 HH:MM[:SS]（当地钟表时间）")
    parser.add_argument("--sex", choices=("男", "女"), default="男",
                        help="性别，决定大运顺逆（默认男）")
    parser.add_argument("--zone", default="Asia/Shanghai",
                        help="时区（默认 Asia/Shanghai；可填固定偏移如 +08:00，或 LMT）")
    parser.add_argument("--longitude", type=float, default=120.0,
                        help="出生地经度，东经为正（默认 120.0）")
    parser.add_argument("--calendar", choices=("solar", "lunar"), default="solar",
                        help="输入历法（默认公历 solar；lunar 为农历）")
    parser.add_argument("--leap", action="store_true", help="农历闰月（配合 --calendar lunar）")
    parser.add_argument("--no-true-solar", action="store_true",
                        help="关闭真太阳时，按北京时间排日时柱")
    parser.add_argument("--policy", choices=("zi23", "lu2016_candidate", "midnight_same_stem"),
                        default=DEFAULT_POLICY, help="换日口径（默认 zi23）")
    parser.add_argument("--json", action="store_true", help="输出 JSON")
    args = parser.parse_args(argv)

    try:
        result = convert(
            f"{args.date} {args.time}",
            args.zone,
            args.longitude,
            calendar=args.calendar,
            leap=args.leap,
            policy=args.policy,
            time_basis="beijing" if args.no_true_solar else "true_solar",
            sex=args.sex,
        )
    except ValueError as exc:
        print(f"错误：{exc}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(_format_result(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
