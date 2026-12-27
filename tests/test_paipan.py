"""回归命例：期望值取自双引擎版（lunar-python + sxtwl 交叉校验）输出。

零依赖运行：python3 -m unittest discover -s tests -v
"""

import subprocess
import sys
import unittest
from datetime import date, datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from paipan import convert, day_pillar, _jie_around, CST


class TestPillars(unittest.TestCase):
    def test_basic_solar(self):
        r = convert("1990-05-15 10:30", "Asia/Shanghai", 116.4, sex="男")
        self.assertEqual(r["pillars"], ["庚午", "辛巳", "庚辰", "辛巳"])
        self.assertEqual(r["civil_lunar"], {"year": 1990, "month": 4, "day": 21, "leap": False})
        self.assertEqual(r["sexagenary_numbers"], [7, 18, 17, 18])
        self.assertEqual(r["luck"]["direction"], "顺行")
        self.assertEqual(r["luck"]["periods"][0]["pillar"], "壬午")
        self.assertTrue(r["luck"]["first_start_local_estimate"].startswith("1997-08-26"))
        self.assertEqual(r["jie"]["next"]["name"], "芒种")

    def test_zi23_late_zi(self):
        # 23:30 真太阳时仍在晚子时：zi23 默认按次日日柱
        r = convert("1990-05-15 23:30", "Asia/Shanghai", 116.4, sex="女")
        self.assertEqual(r["pillars"], ["庚午", "辛巳", "辛巳", "戊子"])
        self.assertEqual(r["luck"]["direction"], "逆行")
        self.assertEqual(r["luck"]["periods"][0]["pillar"], "庚辰")

    def test_policy_switches(self):
        r = convert("1990-05-15 23:30", "Asia/Shanghai", 116.4,
                    sex="女", policy="lu2016_candidate")
        self.assertEqual(r["pillars"], ["庚午", "辛巳", "庚辰", "戊子"])
        r = convert("1990-05-15 23:30", "Asia/Shanghai", 116.4,
                    sex="女", policy="midnight_same_stem")
        self.assertEqual(r["pillars"], ["庚午", "辛巳", "庚辰", "丙子"])

    def test_lichun_boundary(self):
        # 2024 立春 16:26:53（北京时间）：交节前癸卯年乙丑月，交节后甲辰年丙寅月
        before = convert("2024-02-04 16:00", "Asia/Shanghai", 120.0, sex="男")
        after = convert("2024-02-04 17:00", "Asia/Shanghai", 120.0, sex="女")
        self.assertEqual(before["pillars"], ["癸卯", "乙丑", "戊戌", "庚申"])
        self.assertEqual(after["pillars"], ["甲辰", "丙寅", "戊戌", "庚申"])

    def test_day_anchor(self):
        self.assertEqual(day_pillar(date(1949, 10, 1)), "甲子")
        self.assertEqual(day_pillar(date(2000, 1, 1)), "戊午")
        r = convert("1949-10-01 15:00", "Asia/Shanghai", 116.4, sex="男")
        self.assertEqual(r["pillars"], ["己丑", "癸酉", "甲子", "辛未"])

    def test_early_zi_and_luck(self):
        r = convert("2000-01-01 00:00", "Asia/Shanghai", 120.0, sex="女")
        self.assertEqual(r["pillars"], ["己卯", "丙子", "戊午", "壬子"])
        self.assertEqual(r["luck"]["direction"], "顺行")
        self.assertEqual(r["luck"]["periods"][0]["pillar"], "丁丑")

    def test_lunar_input(self):
        r = convert("1990-04-21 10:30", "Asia/Shanghai", 116.4,
                    sex="男", calendar="lunar")
        self.assertEqual(r["pillars"], ["庚午", "辛巳", "庚辰", "辛巳"])

    def test_lunar_leap_input(self):
        r = convert("2023-02-01 12:00", "Asia/Shanghai", 120.0,
                    sex="女", calendar="lunar", leap=True)
        self.assertEqual(r["pillars"], ["癸卯", "乙卯", "己卯", "庚午"])

    def test_beijing_basis_switch(self):
        r = convert("1990-05-15 10:30", "Asia/Shanghai", 87.6,
                    sex="男", time_basis="beijing")
        self.assertEqual(r["pillars"], ["庚午", "辛巳", "庚辰", "辛巳"])
        self.assertEqual(r["time_basis"], "beijing")

    def test_no_dst_deduction(self):
        # 美国夏令时期间出生：按标准时偏移解析，dst_seconds 恒为 0
        r = convert("1985-07-15 12:00", "America/New_York", -74.0, sex="女")
        self.assertEqual(r["pillars"], ["乙丑", "癸未", "乙卯", "壬午"])
        self.assertEqual(r["dst_seconds"], 0.0)
        self.assertEqual(r["utc_offset_seconds"], -5 * 3600)

    def test_jie_time_accuracy(self):
        # 2024 立春权威时刻 16:26:53 CST，自算应在 90 秒内
        prev, nxt = _jie_around(datetime(2024, 2, 4, 12, 0, tzinfo=CST))
        self.assertEqual(nxt["name"], "立春")
        expected = datetime(2024, 2, 4, 16, 26, 53, tzinfo=CST)
        self.assertLessEqual(abs((nxt["time"] - expected).total_seconds()), 90)

    def test_errors(self):
        with self.assertRaises(ValueError):
            convert("1850-01-01 12:00", "Asia/Shanghai", 120.0)
        with self.assertRaises(ValueError):
            convert("1990-05-15 10:30", "Asia/Shanghai", 999.0)
        with self.assertRaises(ValueError):
            convert("1990-05-15", "Asia/Shanghai", 120.0)


class TestCli(unittest.TestCase):
    def test_cli_smoke(self):
        root = Path(__file__).resolve().parent.parent
        out = subprocess.run(
            [sys.executable, "paipan.py", "1990-05-15", "10:30"],
            cwd=root, capture_output=True, text=True, timeout=60,
        )
        self.assertEqual(out.returncode, 0, out.stderr)
        self.assertIn("四柱：庚午 辛巳 庚辰 辛巳", out.stdout)
        self.assertIn("大运", out.stdout)


if __name__ == "__main__":
    unittest.main()
