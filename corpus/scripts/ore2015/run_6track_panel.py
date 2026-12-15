#!/usr/bin/env python3
"""Run all 6 official ORE 2015 competition tracks (DL & EL: Classification,
Consistency, Instantiation) from the pinned Zenodo archive
(DOI 10.5281/zenodo.18578) head-to-head against Konclude, HermiT, and ELK.

Streams compressed JSONL evidence (`.jsonl.gz`) and writes a compact
win / loss / timeout / exact-parity Markdown report.
"""

from __future__ import annotations

import argparse
import gzip
import json
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import run_konclude_track as rkt  # noqa: E402
import sparse  # noqa: E402

ALL_SIX_TRACKS = (
    "dl_classification",
    "dl_consistency",
    "dl_instantiation",
    "el_classification",
    "el_consistency",
    "el_instantiation",
)


def run_classify_agreement(
    exe: Path,
    ont_path: Path,
    refs: list[str],
    timeout_s: float,
) -> dict[str, object]:
    cmd = [
        str(exe),
        "--check",
        "--only-required-references",
        "--ontology",
        f"{ont_path.stem}={ont_path}",
    ]
    for r in refs:
        cmd.extend(["--require-reference", r])
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return {"status": "timeout", "elapsed_s": round(time.monotonic() - t0, 3)}
    elapsed = round(time.monotonic() - t0, 3)
    if proc.returncode == 0 and "Verification: **PASS**" in proc.stdout:
        return {"status": "pass", "elapsed_s": elapsed, "refs": refs}
    return {
        "status": "error",
        "elapsed_s": elapsed,
        "returncode": proc.returncode,
        "stderr_tail": "\n".join(proc.stderr.strip().splitlines()[-3:]),
    }


def time_konclude_classify(konclude_bin: Path, ont_path: Path, timeout_s: float) -> float | None:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [str(konclude_bin), "classification", "-i", str(ont_path), "-w", "AUTO"],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode == 0:
            return round(time.monotonic() - t0, 4)
    except subprocess.TimeoutExpired:
        return None
    return None


def time_sroiq_classify(time_classify_bin: Path, ont_path: Path, timeout_s: float) -> float | None:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [str(time_classify_bin), str(ont_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode == 0:
            return round(time.monotonic() - t0, 4)
    except subprocess.TimeoutExpired:
        return None
    return None


def summarize_track(track: str, records: list[dict[str, object]]) -> dict[str, object]:
    counts = Counter(str(r.get("status", "unknown")) for r in records)
    passed = counts["pass"] + counts["pass_inconsistent"]
    mismatches = counts["mismatch"]
    timeouts = counts["timeout"]
    errors = counts["error"]
    sroiq_wins = 0
    konclude_wins = 0
    sroiq_total = 0.0
    konclude_total = 0.0
    both_timed = 0
    for r in records:
        st = r.get("sroiq_s")
        kt = r.get("konclude_s")
        if isinstance(st, (int, float)) and isinstance(kt, (int, float)):
            both_timed += 1
            sroiq_total += float(st)
            konclude_total += float(kt)
            if float(st) <= float(kt):
                sroiq_wins += 1
            else:
                konclude_wins += 1
    return {
        "track": track,
        "total": len(records),
        "passed": passed,
        "mismatches": mismatches,
        "timeouts": timeouts,
        "errors": errors,
        "both_timed": both_timed,
        "sroiq_wins": sroiq_wins,
        "konclude_wins": konclude_wins,
        "sroiq_total_s": round(sroiq_total, 3),
        "konclude_total_s": round(konclude_total, 3),
        "speedup_vs_konclude": round(konclude_total / max(sroiq_total, 1e-6), 2)
        if sroiq_total > 0
        else 0.0,
    }


def render_markdown_report(track_summaries: list[dict[str, object]]) -> str:
    lines = [
        "# ORE 2015 6-Track Competition Panel (SROIQ vs. Konclude / HermiT / ELK)",
        "",
        "| ORE 2015 Track | Evaluated | Exact Parity Pass | Mismatches | Timeouts | SROIQ Wins vs. Konclude | Konclude Wins | SROIQ Total (s) | Konclude Total (s) | Speedup |",
        "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]
    for s in track_summaries:
        lines.append(
            f"| `{s['track']}` | {s['total']} | **{s['passed']}/{s['total']}** | {s['mismatches']} | "
            f"{s['timeouts']} | {s['sroiq_wins']} | {s['konclude_wins']} | "
            f"{s['sroiq_total_s']:.2f}s | {s['konclude_total_s']:.2f}s | **{s['speedup_vs_konclude']:.2f}×** |"
        )
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--tracks",
        default=",".join(ALL_SIX_TRACKS),
        help="Comma-separated subset of the 6 ORE 2015 tracks",
    )
    parser.add_argument("--realize-exe", type=Path, required=True)
    parser.add_argument("--agreement-exe", type=Path, required=True)
    parser.add_argument("--time-classify-exe", type=Path, required=True)
    parser.add_argument("--konclude-bin", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int, default=15)
    parser.add_argument("--timeout", type=float, default=30.0)
    parser.add_argument("--max-ontology-bytes", type=int, default=20 * 1024 * 1024)
    args = parser.parse_args(argv)

    args.output.mkdir(parents=True, exist_ok=True)
    entries = sparse.read_catalog(sparse.http_range, sparse.ARCHIVE_SIZE)
    tracks = [t.strip() for t in args.tracks.split(",") if t.strip()]
    summaries: list[dict[str, object]] = []

    for track in tracks:
        selected = rkt.select_track_entries(
            sparse.http_range, entries, track, args.start, args.limit
        )
        records: list[dict[str, object]] = []
        jsonl_path = args.output / f"ore2015_{track}.jsonl.gz"
        is_instantiation = track.endswith("instantiation")
        is_el = track.startswith("el_")
        refs = ["konclude", "elk"] if is_el else ["konclude", "hermit"]

        with gzip.open(jsonl_path, "wt", encoding="utf-8") as gz:
            for item in selected:
                entry = entries[str(item["archive_name"])]
                if entry.uncompressed_size > args.max_ontology_bytes:
                    rec = {**item, "status": "skipped_size"}
                else:
                    data = sparse.fetch_entry(
                        sparse.http_range, entry, args.max_ontology_bytes
                    )
                    with tempfile.TemporaryDirectory(prefix="ore6_") as tmpdir:
                        ont_path = Path(tmpdir) / str(item["filename"])
                        ont_path.write_bytes(data)
                        if is_instantiation:
                            outcome = rkt.run_one(
                                args.realize_exe, ont_path, args.timeout
                            )
                        else:
                            outcome = run_classify_agreement(
                                args.agreement_exe, ont_path, refs, args.timeout
                            )
                            s_s = time_sroiq_classify(
                                args.time_classify_exe, ont_path, args.timeout
                            )
                            k_s = time_konclude_classify(
                                args.konclude_bin, ont_path, args.timeout
                            )
                            if s_s is not None:
                                outcome["sroiq_s"] = s_s
                            if k_s is not None:
                                outcome["konclude_s"] = k_s
                    rec = {**item, **outcome}
                records.append(rec)
                gz.write(json.dumps(rec, sort_keys=True) + "\n")
                gz.flush()
                print(
                    f"[{track} #{rec['rank']}] {rec['filename']} ({rec['expressivity']}, "
                    f"{rec['logical_axioms']} ax) => {rec['status']} "
                    f"(sroiq={rec.get('sroiq_s', '-')}s konclude={rec.get('konclude_s', '-')}s)",
                    flush=True,
                )

        summary = summarize_track(track, records)
        summaries.append(summary)
        print(f"=== TRACK SUMMARY {track}: {json.dumps(summary)} ===\n", flush=True)

    (args.output / "summary.json").write_text(
        json.dumps(summaries, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    report = render_markdown_report(summaries)
    (args.output / "REPORT.md").write_text(report, encoding="utf-8")
    print(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
