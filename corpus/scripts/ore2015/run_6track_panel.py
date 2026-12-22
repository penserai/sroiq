#!/usr/bin/env python3
"""Run all 6 official ORE 2015 competition tracks (DL & EL: Classification,
Consistency, Instantiation) from the pinned Zenodo archive
(DOI 10.5281/zenodo.18578) head-to-head against Konclude, HermiT, and ELK.

Streams compressed JSONL evidence (`.jsonl.gz`) and writes a compact
win / loss / timeout / exact-parity Markdown report.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import math
import os
import re
import signal
import statistics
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


def _run_pg(cmd: list[str], timeout_s: float) -> subprocess.CompletedProcess[str]:
    """Run *cmd* in its own process group and SIGKILL the entire group on timeout.

    Prevents timed-out wrapper binaries (e.g. `reasoner-agreement` spawning a
    `HermitDriver` JVM) from leaving orphaned child processes burning CPU
    during subsequent tracks.
    """
    proc = subprocess.Popen(
        cmd,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        stdout, stderr = proc.communicate(timeout=timeout_s)
        return subprocess.CompletedProcess(cmd, proc.returncode, stdout, stderr)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            proc.communicate(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
        raise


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
        proc = _run_pg(cmd, timeout_s)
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


def parse_sroiq_consistency_verdict(stdout: str, stderr: str) -> str | None:
    text = f"{stdout}\n{stderr}"
    if "(Inconsistent)" in text:
        return "inconsistent"
    if "(Consistent)" in text:
        return "consistent"
    return None


def parse_konclude_consistency_verdict(stdout: str, stderr: str) -> str | None:
    text = f"{stdout}\n{stderr}".lower()
    if "is inconsistent." in text:
        return "inconsistent"
    if "is consistent." in text:
        return "consistent"
    return None


def run_sroiq_consistency(
    time_classify_bin: Path, ont_path: Path, timeout_s: float
) -> tuple[str, float | None]:
    t0 = time.monotonic()
    try:
        proc = _run_pg(
            [
                str(time_classify_bin),
                str(ont_path),
                "--consistency-only",
                "--skip-projection-reports",
            ],
            timeout_s,
        )
    except subprocess.TimeoutExpired:
        return ("timeout", None)
    elapsed = round(time.monotonic() - t0, 4)
    if proc.returncode != 0:
        return ("error", None)
    verdict = parse_sroiq_consistency_verdict(proc.stdout, proc.stderr)
    if verdict is None:
        return ("error", None)
    return (verdict, elapsed)


def run_konclude_consistency(
    konclude_bin: Path, ont_path: Path, timeout_s: float
) -> tuple[str, float | None]:
    t0 = time.monotonic()
    try:
        proc = _run_pg(
            [str(konclude_bin), "consistency", "-i", str(ont_path), "-w", "AUTO"],
            timeout_s,
        )
    except subprocess.TimeoutExpired:
        return ("timeout", None)
    elapsed = round(time.monotonic() - t0, 4)
    if proc.returncode != 0:
        return ("error", None)
    verdict = parse_konclude_consistency_verdict(proc.stdout, proc.stderr)
    if verdict is None:
        return ("error", None)
    return (verdict, elapsed)


def run_consistency_agreement(
    time_classify_bin: Path,
    konclude_bin: Path,
    ont_path: Path,
    timeout_s: float,
) -> dict[str, object]:
    s_verdict, s_s = run_sroiq_consistency(time_classify_bin, ont_path, timeout_s)
    k_verdict, k_s = run_konclude_consistency(konclude_bin, ont_path, timeout_s)
    out: dict[str, object] = {
        "sroiq_verdict": s_verdict,
        "konclude_verdict": k_verdict,
    }
    if s_s is not None:
        out["sroiq_s"] = s_s
    if k_s is not None:
        out["konclude_s"] = k_s
    if s_verdict == "timeout" or k_verdict == "timeout":
        out["status"] = "timeout"
    elif s_verdict in ("consistent", "inconsistent") and s_verdict == k_verdict:
        out["status"] = "pass" if s_verdict == "consistent" else "pass_inconsistent"
    elif s_verdict in ("consistent", "inconsistent") and k_verdict in ("consistent", "inconsistent"):
        out["status"] = "mismatch"
    else:
        out["status"] = "error"
    return out


def time_konclude_classify(konclude_bin: Path, ont_path: Path, timeout_s: float) -> float | None:
    t0 = time.monotonic()
    try:
        proc = _run_pg(
            [str(konclude_bin), "classification", "-i", str(ont_path), "-w", "AUTO"],
            timeout_s,
        )
        if proc.returncode == 0:
            return round(time.monotonic() - t0, 4)
    except subprocess.TimeoutExpired:
        return None
    return None


def time_sroiq_classify(time_classify_bin: Path, ont_path: Path, timeout_s: float) -> float | None:
    t0 = time.monotonic()
    try:
        proc = _run_pg(
            [str(time_classify_bin), str(ont_path), "--skip-projection-reports"],
            timeout_s,
        )
        if proc.returncode == 0:
            return round(time.monotonic() - t0, 4)
    except subprocess.TimeoutExpired:
        return None
    return None


def summarize_track(track: str, records: list[dict[str, object]]) -> dict[str, object]:
    counts = Counter(str(r.get("status", "unknown")) for r in records)
    skipped = counts["skipped_size"]
    non_skipped = len(records) - skipped
    passed = counts["pass"] + counts["pass_inconsistent"]
    mismatches = counts["mismatch"]
    timeouts = counts["timeout"]
    errors = counts["error"]
    sroiq_timeouts = 0
    ref_timeouts = 0
    sroiq_wins = 0
    konclude_wins = 0
    sroiq_total = 0.0
    konclude_total = 0.0
    both_timed = 0
    ratios: list[float] = []
    for r in records:
        if r.get("status") == "skipped_size":
            continue
        st = r.get("sroiq_s")
        kt = r.get("konclude_s")
        if r.get("status") == "timeout":
            s_missing = not isinstance(st, (int, float))
            k_missing = not isinstance(kt, (int, float))
            if s_missing:
                sroiq_timeouts += 1
            if k_missing or not s_missing:
                ref_timeouts += 1
        if isinstance(st, (int, float)) and isinstance(kt, (int, float)):
            both_timed += 1
            sroiq_total += float(st)
            konclude_total += float(kt)
            ratios.append(max(float(kt), 0.005) / max(float(st), 0.005))
            if float(st) <= float(kt):
                sroiq_wins += 1
            else:
                konclude_wins += 1
    geomean = round(math.exp(sum(math.log(x) for x in ratios) / len(ratios)), 2) if ratios else 0.0
    median = round(statistics.median(ratios), 2) if ratios else 0.0
    agg = round(konclude_total / max(sroiq_total, 1e-6), 2) if sroiq_total > 0 else 0.0
    return {
        "track": track,
        "total": len(records),
        "evaluated": len(records),
        "skipped_size_gt_20mib": skipped,
        "non_skipped": non_skipped,
        "passed": passed,
        "exact_parity_pass": passed,
        "mismatches": mismatches,
        "timeouts": timeouts,
        "sroiq_timeouts_20s": sroiq_timeouts,
        "reference_timeouts_20s": ref_timeouts,
        "errors": errors,
        "both_timed": both_timed,
        "both_timed_vs_konclude": both_timed,
        "sroiq_wins": sroiq_wins,
        "konclude_wins": konclude_wins,
        "sroiq_total_s": round(sroiq_total, 3),
        "konclude_total_s": round(konclude_total, 3),
        "speedup_vs_konclude": agg,
        "aggregate_speedup": agg,
        "geomean_speedup": geomean,
        "median_speedup": median,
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

    all_records: list[dict[str, object]] = []
    for track in tracks:
        selected = rkt.select_track_entries(
            sparse.http_range, entries, track, args.start, args.limit
        )
        records: list[dict[str, object]] = []
        jsonl_path = args.output / f"ore2015_{track}.jsonl.gz"
        is_instantiation = track.endswith("instantiation")
        is_consistency = track.endswith("consistency")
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
                        elif is_consistency:
                            outcome = run_consistency_agreement(
                                args.time_classify_exe,
                                args.konclude_bin,
                                ont_path,
                                args.timeout,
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
                all_records.append(rec)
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

    csv_fields = [
        "track",
        "rank",
        "filename",
        "crc32",
        "expressivity",
        "classes",
        "individuals",
        "logical_axioms",
        "uncompressed_bytes",
        "status",
        "sroiq_s",
        "konclude_s",
    ]
    with (args.output / "ore2015_6track_per_ontology.csv").open(
        "w", encoding="utf-8", newline=""
    ) as fh:
        writer = csv.DictWriter(fh, fieldnames=csv_fields)
        writer.writeheader()
        for rec in all_records:
            row = {k: rec.get(k, "") for k in csv_fields}
            if row["uncompressed_bytes"] == "" and "uncompressed_size" in rec:
                row["uncompressed_bytes"] = rec["uncompressed_size"]
            writer.writerow(row)

    (args.output / "summary.json").write_text(
        json.dumps(summaries, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    report = render_markdown_report(summaries)
    (args.output / "REPORT.md").write_text(report, encoding="utf-8")
    print(report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
