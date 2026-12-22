#!/usr/bin/env python3
"""Stream any ORE 2015 DL track (classification, instantiation, consistency)
from the pinned Zenodo archive (DOI 10.5281/zenodo.18578) through SROIQ vs.
Konclude (`realize_agreement`), writing compressed streaming JSONL results and
a compact Markdown summary.

Never retains the 725 MB archive or uncompressed ontology files on disk.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from collections import Counter
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import sparse  # noqa: E402

VALID_TRACKS = {
    # Short aliases (DL tracks — backward compatible)
    "classification": "pool_sample/dl/classification",
    "instantiation": "pool_sample/dl/instantiation",
    "consistency": "pool_sample/dl/consistency",
    # Explicit 6-track ORE 2015 official competition names
    "dl_classification": "pool_sample/dl/classification",
    "dl_consistency": "pool_sample/dl/consistency",
    "dl_instantiation": "pool_sample/dl/instantiation",
    "el_classification": "pool_sample/el/classification",
    "el_consistency": "pool_sample/el/consistency",
    "el_instantiation": "pool_sample/el/instantiation",
}

PASS_RE = re.compile(
    r"PASS\s+pairs=(\d+)\s+sroiq=([0-9.]+)s\s+konclude=([0-9.]+)s"
)
INCONSISTENT_RE = re.compile(
    r"PASS\s+\(inconsistent\)\s+sroiq=([0-9.]+)s\s+konclude=([0-9.]+)s"
)
MISMATCH_RE = re.compile(
    r"MISMATCH\s+sroiq_pairs=(\d+)\s+konclude_pairs=(\d+)\s+missing=(\d+)\s+unexpected=(\d+)"
)


def select_track_entries(
    fetch: sparse.RangeReader,
    entries: dict[str, sparse.ZipEntry],
    track: str,
    start: int,
    limit: int,
) -> list[dict[str, object]]:
    if track not in VALID_TRACKS:
        raise ValueError(f"unsupported ORE 2015 track {track!r}; expected {sorted(VALID_TRACKS)}")
    prefix = VALID_TRACKS[track]
    order_entry = entries[f"{prefix}/fileorder.txt"]
    metadata_entry = entries[f"{prefix}/metadata.csv"]
    order = sparse.fetch_entry(fetch, order_entry, 1024 * 1024).decode("utf-8").splitlines()
    metadata_text = sparse.fetch_entry(fetch, metadata_entry, 2 * 1024 * 1024).decode("utf-8")
    metadata = {row["ore2015_filename"]: row for row in csv.DictReader(metadata_text.splitlines())}
    sparse.require(0 <= start < len(order), f"start={start} outside track length {len(order)}")
    end = min(len(order), start + limit)
    selected = []
    for rank, filename in enumerate(order[start:end], start=start):
        archive_name = f"pool_sample/files/{filename}"
        if archive_name not in entries:
            continue
        entry = entries[archive_name]
        row = metadata.get(filename, {})
        selected.append(
            {
                "rank": rank,
                "track": track,
                "filename": filename,
                "archive_name": archive_name,
                "uncompressed_size": entry.uncompressed_size,
                "crc32": f"{entry.crc32:08x}",
                "expressivity": row.get("expressivity_incl") or row.get("expressivity") or "",
                "logical_axioms": int(row.get("logical_axiom_count_incl") or 0),
                "classes": int(row.get("class_count_incl") or 0),
                "individuals": int(row.get("indiv_count_incl") or 0),
            }
        )
    return selected


def parse_agreement_output(stdout: str, stderr: str, returncode: int) -> dict[str, object]:
    for line in stdout.splitlines():
        if m := PASS_RE.search(line):
            return {
                "status": "pass",
                "pairs": int(m.group(1)),
                "sroiq_s": float(m.group(2)),
                "konclude_s": float(m.group(3)),
            }
        if m := INCONSISTENT_RE.search(line):
            return {
                "status": "pass_inconsistent",
                "pairs": 0,
                "sroiq_s": float(m.group(1)),
                "konclude_s": float(m.group(2)),
            }
        if m := MISMATCH_RE.search(line):
            return {
                "status": "mismatch",
                "sroiq_pairs": int(m.group(1)),
                "konclude_pairs": int(m.group(2)),
                "missing": int(m.group(3)),
                "unexpected": int(m.group(4)),
            }
    if returncode == 0 and "PASS" in stdout:
        return {"status": "pass", "detail": stdout.strip().splitlines()[-1]}
    return {
        "status": "error",
        "returncode": returncode,
        "stderr_tail": "\n".join(stderr.strip().splitlines()[-5:]),
        "stdout_tail": "\n".join(stdout.strip().splitlines()[-5:]),
    }


def run_one(exe: Path, ontology_path: Path, timeout: float) -> dict[str, object]:
    t0 = time.monotonic()
    proc = subprocess.Popen(
        [str(exe), str(ontology_path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        stdout, stderr = proc.communicate(timeout=timeout)
        res = parse_agreement_output(stdout, stderr, proc.returncode)
        res["wall_s"] = round(time.monotonic() - t0, 3)
        return res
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
        return {"status": "timeout", "wall_s": round(time.monotonic() - t0, 3)}


def summarize(records: list[dict[str, object]]) -> dict[str, object]:
    counts = Counter(str(r.get("status", "unknown")) for r in records)
    sroiq_total = sum(float(r["sroiq_s"]) for r in records if "sroiq_s" in r)
    konclude_total = sum(float(r["konclude_s"]) for r in records if "konclude_s" in r)
    passed = counts["pass"] + counts["pass_inconsistent"]
    return {
        "total": len(records),
        "passed": passed,
        "counts": dict(counts),
        "sroiq_total_s": round(sroiq_total, 3),
        "konclude_total_s": round(konclude_total, 3),
        "speedup": round(konclude_total / max(sroiq_total, 1e-6), 2) if sroiq_total > 0 else 0.0,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--track",
        choices=sorted(VALID_TRACKS),
        default="instantiation",
        help="ORE 2015 DL track to evaluate",
    )
    parser.add_argument("--exe", type=Path, required=True, help="Path to release realize_agreement binary")
    parser.add_argument("--output", type=Path, required=True, help="Output directory for compressed JSONL + summary")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int, default=10)
    parser.add_argument("--timeout", type=float, default=60.0)
    parser.add_argument("--max-ontology-bytes", type=int, default=50 * 1024 * 1024)
    args = parser.parse_args(argv)

    args.output.mkdir(parents=True, exist_ok=True)
    entries = sparse.read_catalog(sparse.http_range, sparse.ARCHIVE_SIZE)
    selected = select_track_entries(sparse.http_range, entries, args.track, args.start, args.limit)

    records: list[dict[str, object]] = []
    jsonl_path = args.output / f"ore2015_{args.track}_{args.start}_{args.start + len(selected) - 1}.jsonl.gz"

    with gzip.open(jsonl_path, "wt", encoding="utf-8") as gz:
        for item in selected:
            entry = entries[str(item["archive_name"])]
            if entry.uncompressed_size > args.max_ontology_bytes:
                rec = {**item, "status": "skipped_size"}
            else:
                data = sparse.fetch_entry(sparse.http_range, entry, args.max_ontology_bytes)
                with tempfile.TemporaryDirectory(prefix="ore2015_") as tmpdir:
                    ont_path = Path(tmpdir) / str(item["filename"])
                    ont_path.write_bytes(data)
                    outcome = run_one(args.exe, ont_path, args.timeout)
                rec = {**item, **outcome}
            records.append(rec)
            gz.write(json.dumps(rec, sort_keys=True) + "\n")
            gz.flush()
            print(
                f"[{args.track} #{rec['rank']}] {rec['filename']} ({rec['expressivity']}, "
                f"{rec['logical_axioms']} ax, {rec['individuals']} ind) => {rec['status']} "
                f"(sroiq={rec.get('sroiq_s', '-')}s konclude={rec.get('konclude_s', '-')}s)",
                flush=True,
            )

    summary = summarize(records)
    summary_path = args.output / "summary.json"
    summary_path.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"\nSUMMARY ({args.track} {args.start}..{args.start + len(selected)}): {json.dumps(summary)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
