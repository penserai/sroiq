#!/usr/bin/env python3
"""Unit tests for run_konclude_track.py (offline, no network required)."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import run_konclude_track as rkt  # noqa: E402


class RunKoncludeTrackTests(unittest.TestCase):
    def test_parse_pass_and_inconsistent_and_mismatch(self) -> None:
        p = rkt.parse_agreement_output("PASS pairs=1714 sroiq=0.23s konclude=0.87s\n", "", 0)
        self.assertEqual(p["status"], "pass")
        self.assertEqual(p["pairs"], 1714)
        self.assertAlmostEqual(p["sroiq_s"], 0.23)
        self.assertAlmostEqual(p["konclude_s"], 0.87)

        inc = rkt.parse_agreement_output("PASS (inconsistent) sroiq=0.04s konclude=0.12s\n", "", 0)
        self.assertEqual(inc["status"], "pass_inconsistent")
        self.assertAlmostEqual(inc["sroiq_s"], 0.04)

        mm = rkt.parse_agreement_output(
            "MISMATCH sroiq_pairs=10 konclude_pairs=12 missing=2 unexpected=0\n", "", 1
        )
        self.assertEqual(mm["status"], "mismatch")
        self.assertEqual(mm["missing"], 2)

    def test_summarize_aggregates_speedup(self) -> None:
        summary = rkt.summarize(
            [
                {"status": "pass", "sroiq_s": 0.20, "konclude_s": 0.80},
                {"status": "pass_inconsistent", "sroiq_s": 0.30, "konclude_s": 1.20},
                {"status": "timeout"},
            ]
        )
        self.assertEqual(summary["total"], 3)
        self.assertEqual(summary["passed"], 2)
        self.assertAlmostEqual(summary["sroiq_total_s"], 0.5)
        self.assertAlmostEqual(summary["konclude_total_s"], 2.0)
        self.assertAlmostEqual(summary["speedup"], 4.0)


if __name__ == "__main__":
    unittest.main()
