#!/usr/bin/env python3
"""Offline unit tests for run_6track_panel.py consistency & summary helpers."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import run_6track_panel as r6p  # noqa: E402


class Run6TrackPanelTests(unittest.TestCase):
    def test_parse_consistency_verdicts(self) -> None:
        self.assertEqual(
            r6p.parse_sroiq_consistency_verdict("consistency: 12.25ms (Consistent)\n", ""),
            "consistent",
        )
        self.assertEqual(
            r6p.parse_sroiq_consistency_verdict("consistency: 1.02ms (Inconsistent)\n", ""),
            "inconsistent",
        )
        self.assertIsNone(r6p.parse_sroiq_consistency_verdict("compile: 1.0ms\n", ""))

        self.assertEqual(
            r6p.parse_konclude_consistency_verdict(
                "{info} >> Ontology '/tmp/a.owl' is consistent.\n", ""
            ),
            "consistent",
        )
        self.assertEqual(
            r6p.parse_konclude_consistency_verdict(
                "{info} >> Ontology '/tmp/a.owl' is inconsistent.\n", ""
            ),
            "inconsistent",
        )
        self.assertIsNone(r6p.parse_konclude_consistency_verdict("error\n", ""))

    def test_summarize_track_splits_sroiq_and_ref_timeouts(self) -> None:
        summary = r6p.summarize_track(
            "dl_consistency",
            [
                {"status": "skipped_size"},
                {"status": "pass", "sroiq_s": 0.05, "konclude_s": 0.50},
                {"status": "pass_inconsistent", "sroiq_s": 0.10, "konclude_s": 0.20},
                {"status": "timeout", "sroiq_s": 0.25, "konclude_s": 0.15},
            ],
        )
        self.assertEqual(summary["evaluated"], 4)
        self.assertEqual(summary["skipped_size_gt_20mib"], 1)
        self.assertEqual(summary["non_skipped"], 3)
        self.assertEqual(summary["exact_parity_pass"], 2)
        self.assertEqual(summary["sroiq_timeouts_20s"], 0)
        self.assertEqual(summary["reference_timeouts_20s"], 1)
        self.assertEqual(summary["both_timed_vs_konclude"], 3)
        self.assertEqual(summary["sroiq_wins"], 2)
        self.assertEqual(summary["konclude_wins"], 1)


if __name__ == "__main__":
    unittest.main()
