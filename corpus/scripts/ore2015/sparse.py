#!/usr/bin/env python3
"""Stream a pinned ORE 2015 sample through the strict reasoner-agreement gate.

The 725 MB competition archive is never materialized. Its ZIP central directory
is fetched with HTTP ranges, selected entries are downloaded and CRC-checked one
at a time, and each uncompressed ontology is deleted after its subprocess exits.
"""

from __future__ import annotations

import argparse
import binascii
import csv
import gzip
import hashlib
import http.client
import json
import math
import os
import signal
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
import zlib
from collections import Counter
from dataclasses import asdict, dataclass
from pathlib import Path, PurePosixPath
from typing import Callable

RECORD_ID = 18578
DOI = "10.5281/zenodo.18578"
ARCHIVE_NAME = "ore2015_sample.zip"
ARCHIVE_SIZE = 725_398_299
ARCHIVE_MD5 = "109f04cf8f124eb551d33c100e549730"
CONTENT_URL = (
    "https://zenodo.org/api/records/18578/files/ore2015_sample.zip/content"
)
TRACK = "pool_sample/dl/classification"
EXPECTED_ENTRIES = 1_952
MAX_CATALOG_BYTES = 4 * 1024 * 1024
DEFAULT_MAX_ONTOLOGY_BYTES = 1024 * 1024 * 1024
HTTP_RANGE_CHUNK_BYTES = 4 * 1024 * 1024


@dataclass(frozen=True)
class ZipEntry:
    name: str
    flags: int
    method: int
    crc32: int
    compressed_size: int
    uncompressed_size: int
    local_offset: int
    next_offset: int


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def http_range(start: int, end: int, *, retries: int = 5) -> bytes:
    require(0 <= start <= end < ARCHIVE_SIZE, "invalid archive range")
    expected = end - start + 1
    if expected > HTTP_RANGE_CHUNK_BYTES:
        chunks = []
        chunk_start = start
        while chunk_start <= end:
            chunk_end = min(end, chunk_start + HTTP_RANGE_CHUNK_BYTES - 1)
            chunks.append(http_range(chunk_start, chunk_end, retries=retries))
            chunk_start = chunk_end + 1
        data = b"".join(chunks)
        require(len(data) == expected, "short chunked range response")
        return data
    for attempt in range(retries):
        request = urllib.request.Request(
            CONTENT_URL,
            headers={
                "Range": f"bytes={start}-{end}",
                "User-Agent": "sroiq-ore2015/1",
            },
        )
        try:
            with urllib.request.urlopen(request, timeout=120) as response:
                data = response.read()
                require(response.status == 206, f"range returned HTTP {response.status}")
                require(len(data) == expected, "short or expanded range response")
                content_range = response.headers.get("Content-Range", "")
                require(
                    content_range == f"bytes {start}-{end}/{ARCHIVE_SIZE}",
                    f"unexpected Content-Range {content_range!r}",
                )
                return data
        except urllib.error.HTTPError as error:
            if error.code != 429 and not 500 <= error.code < 600:
                raise
            if attempt + 1 == retries:
                raise
            retry_after = error.headers.get("Retry-After", "1")
            try:
                delay = max(1.0, min(float(retry_after), 60.0))
            except ValueError:
                delay = 1.0
            time.sleep(delay)
        except (
            ConnectionError,
            TimeoutError,
            http.client.IncompleteRead,
            urllib.error.URLError,
        ):
            if attempt + 1 == retries:
                raise
            time.sleep(min(2**attempt, 30))
    raise AssertionError("unreachable retry loop")


RangeReader = Callable[[int, int], bytes]


def read_catalog(fetch: RangeReader, archive_size: int = ARCHIVE_SIZE) -> dict[str, ZipEntry]:
    tail_start = max(0, archive_size - 65_557)
    tail = fetch(tail_start, archive_size - 1)
    eocd_at = tail.rfind(b"PK\x05\x06")
    require(eocd_at >= 0, "ZIP end-of-central-directory not found")
    require(eocd_at + 22 <= len(tail), "truncated ZIP end record")
    (
        signature,
        disk,
        directory_disk,
        disk_entries,
        total_entries,
        directory_size,
        directory_offset,
        comment_length,
    ) = struct.unpack_from("<4s4H2LH", tail, eocd_at)
    require(signature == b"PK\x05\x06", "bad ZIP end signature")
    require(disk == directory_disk == 0, "multi-disk ZIP is unsupported")
    require(disk_entries == total_entries, "split ZIP central directory")
    require(total_entries == EXPECTED_ENTRIES, "unexpected ORE archive entry count")
    require(0 < directory_size <= MAX_CATALOG_BYTES, "invalid central directory size")
    require(comment_length == 0, "unexpected ZIP comment")
    require(directory_offset + directory_size + 22 == archive_size, "ZIP layout mismatch")
    central = fetch(directory_offset, directory_offset + directory_size - 1)

    records: list[tuple[str, int, int, int, int, int, int]] = []
    offset = 0
    while offset < len(central):
        require(offset + 46 <= len(central), "truncated central directory record")
        fields = struct.unpack_from("<4s6H3L5H2L", central, offset)
        require(fields[0] == b"PK\x01\x02", "bad central directory signature")
        flags, method = fields[3], fields[4]
        crc32, compressed_size, uncompressed_size = fields[7:10]
        name_length, extra_length, comment_length = fields[10:13]
        local_offset = fields[-1]
        end = offset + 46 + name_length + extra_length + comment_length
        require(end <= len(central), "truncated central directory name")
        name = central[offset + 46 : offset + 46 + name_length].decode("utf-8")
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts, "unsafe ZIP path")
        records.append(
            (name, flags, method, crc32, compressed_size, uncompressed_size, local_offset)
        )
        offset = end
    require(len(records) == total_entries, "central directory entry count mismatch")
    by_offset = sorted(records, key=lambda record: record[-1])
    require(len({record[-1] for record in records}) == len(records), "duplicate local offsets")
    entries: dict[str, ZipEntry] = {}
    for index, record in enumerate(by_offset):
        name, flags, method, crc32, compressed_size, uncompressed_size, local_offset = record
        next_offset = (
            by_offset[index + 1][-1] if index + 1 < len(by_offset) else directory_offset
        )
        require(name not in entries, "duplicate ZIP entry name")
        require(local_offset < next_offset <= directory_offset, "overlapping ZIP entries")
        entries[name] = ZipEntry(
            name,
            flags,
            method,
            crc32,
            compressed_size,
            uncompressed_size,
            local_offset,
            next_offset,
        )
    return entries


def fetch_entry(fetch: RangeReader, entry: ZipEntry, max_uncompressed: int) -> bytes:
    require(entry.flags & 1 == 0, f"encrypted ZIP entry: {entry.name}")
    require(entry.method in (0, 8), f"unsupported ZIP method {entry.method}: {entry.name}")
    require(entry.uncompressed_size <= max_uncompressed, f"entry exceeds byte limit: {entry.name}")
    block = fetch(entry.local_offset, entry.next_offset - 1)
    require(len(block) >= 30, f"truncated local header: {entry.name}")
    fields = struct.unpack_from("<4s5H3L2H", block)
    require(fields[0] == b"PK\x03\x04", f"bad local header: {entry.name}")
    flags, method, name_length, extra_length = fields[2], fields[3], fields[9], fields[10]
    require(flags == entry.flags and method == entry.method, f"local metadata mismatch: {entry.name}")
    data_start = 30 + name_length + extra_length
    require(data_start + entry.compressed_size <= len(block), f"truncated entry: {entry.name}")
    local_name = block[30 : 30 + name_length].decode("utf-8")
    require(local_name == entry.name, f"local name mismatch: {entry.name}")
    compressed = block[data_start : data_start + entry.compressed_size]
    data = zlib.decompress(compressed, -15) if method == 8 else compressed
    require(len(data) == entry.uncompressed_size, f"uncompressed size mismatch: {entry.name}")
    require(binascii.crc32(data) & 0xFFFFFFFF == entry.crc32, f"CRC mismatch: {entry.name}")
    return data


def track_selection(
    fetch: RangeReader,
    entries: dict[str, ZipEntry],
    start: int,
    limit: int,
) -> list[dict[str, object]]:
    order_entry = entries[f"{TRACK}/fileorder.txt"]
    metadata_entry = entries[f"{TRACK}/metadata.csv"]
    order = fetch_entry(fetch, order_entry, 1024 * 1024).decode("utf-8").splitlines()
    metadata_text = fetch_entry(fetch, metadata_entry, 2 * 1024 * 1024).decode("utf-8")
    metadata = {row["ore2015_filename"]: row for row in csv.DictReader(metadata_text.splitlines())}
    require(len(order) == len(set(order)), "duplicate ontology in track order")
    require(0 <= start < len(order), "selection start outside track")
    require(limit > 0 and start + limit <= len(order), "selection exceeds track")
    selected = []
    for rank, filename in enumerate(order[start : start + limit], start=start):
        archive_name = f"pool_sample/files/{filename}"
        require(archive_name in entries, f"track file missing from archive: {filename}")
        require(filename in metadata, f"track file missing metadata: {filename}")
        entry = entries[archive_name]
        row = metadata[filename]
        selected.append(
            {
                "rank": rank,
                "filename": filename,
                "archive_name": archive_name,
                "compressed_size": entry.compressed_size,
                "uncompressed_size": entry.uncompressed_size,
                "crc32": f"{entry.crc32:08x}",
                "expressivity": row.get("expressivity_incl") or row.get("expressivity"),
                "logical_axioms": int(row.get("logical_axiom_count_incl") or 0),
                "classes": int(row.get("class_count_incl") or 0),
                "individuals": int(row.get("indiv_count_incl") or 0),
                "object_properties": int(row.get("obj_property_count_incl") or 0),
                "data_properties": int(row.get("dataproperty_count_incl") or 0),
            }
        )
    return selected


def run_gate(exe: Path, ontology: Path, label: str, timeout: float) -> dict[str, object]:
    command = [
        str(exe),
        "--ontology",
        f"{label}={ontology}",
        "--require-reference",
        "hermit",
        "--require-reference",
        "openllet",
        "--openllet-timeout",
        str(max(1, int(timeout - 5))),
        "--check",
    ]
    started = time.monotonic()
    process = subprocess.Popen(
        command,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        start_new_session=True,
    )
    forwarded_signals: list[int] = []
    watched_signals = [signal.SIGINT, signal.SIGTERM]
    if hasattr(signal, "SIGHUP"):
        watched_signals.append(signal.SIGHUP)
    previous_handlers: dict[int, object] = {}

    def forward(signum: int, _frame: object) -> None:
        forwarded_signals.append(signum)
        try:
            os.killpg(process.pid, signum)
        except (ProcessLookupError, PermissionError):
            pass
        raise SystemExit(128 + signum)

    for signum in watched_signals:
        previous_handlers[signum] = signal.getsignal(signum)
        signal.signal(signum, forward)
    try:
        stdout, stderr = process.communicate(timeout=timeout)
        timed_out = False
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        stdout, stderr = process.communicate()
        timed_out = True
    finally:
        for signum, handler in previous_handlers.items():
            signal.signal(signum, handler)
        if process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except (ProcessLookupError, PermissionError):
                pass
            process.wait()
    require(not forwarded_signals, "gate subprocess interrupted")
    return {
        "status": "timeout" if timed_out else ("pass" if process.returncode == 0 else "failed"),
        "exit_code": process.returncode,
        "wall_seconds": time.monotonic() - started,
        "stdout": stdout,
        "stderr": stderr,
        "command": command,
    }


def write_gzip(path: Path, data: bytes) -> str:
    with path.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as stream:
            stream.write(data)
    return sha256_file(path)


def read_json(path: Path) -> object:
    return json.loads(path.read_text(encoding="utf-8"))


def validate_resume_prefix(
    output: Path,
    selection: list[dict[str, object]],
    state: dict[str, object],
    exe: Path,
    exe_sha256: str,
    args: argparse.Namespace,
) -> list[dict[str, object]]:
    require(state.get("status") == "running", "resume state is not running")
    require(state.get("binary") == str(exe), "resume binary path changed")
    require(state.get("binary_sha256") == exe_sha256, "resume binary identity changed")
    require(state.get("selection_sha256") == sha256_file(output / "selection.json"),
            "resume selection identity changed")
    require(state.get("start") == args.start, "resume start changed")
    require(state.get("limit") == args.limit, "resume limit changed")
    require(state.get("deadline_seconds") == args.timeout, "resume deadline changed")
    require(state.get("max_ontology_bytes") == args.max_ontology_bytes,
            "resume ontology byte limit changed")

    results_path = output / "results.jsonl"
    require(results_path.is_file(), "resume results ledger is missing")
    results = []
    for number, line in enumerate(results_path.read_text(encoding="utf-8").splitlines(), start=1):
        require(line.strip() != "", f"blank resume result line {number}")
        result = json.loads(line)
        require(isinstance(result, dict), f"resume result {number} is not an object")
        require(number <= len(selection), "resume ledger exceeds selection")
        selected = selection[number - 1]
        for key in ("rank", "filename", "archive_name", "compressed_size",
                    "uncompressed_size", "crc32"):
            require(result.get(key) == selected.get(key),
                    f"resume result {number} changed {key}")
        require(result.get("status") in {"pass", "failed", "timeout", "controller_error"},
                f"resume result {number} has invalid status")
        for path_key, hash_key in (("report_path", "report_sha256"),
                                   ("stderr_path", "stderr_sha256")):
            artifact = result.get(path_key)
            digest = result.get(hash_key)
            if artifact is None and digest is None:
                continue
            require(isinstance(artifact, str) and isinstance(digest, str),
                    f"resume result {number} has incomplete artifact identity")
            artifact_path = Path(artifact)
            require(artifact_path.is_file(), f"resume artifact is missing: {artifact_path}")
            require(artifact_path.is_relative_to(output),
                    f"resume artifact is outside output: {artifact_path}")
            require(sha256_file(artifact_path) == digest,
                    f"resume artifact identity changed: {artifact_path}")
        results.append(result)
    require(len(results) < len(selection), "resume ledger is already complete")
    return results


def run(
    args: argparse.Namespace,
    fetch: RangeReader = http_range,
    archive_size: int = ARCHIVE_SIZE,
) -> int:
    require(math.isfinite(args.timeout) and args.timeout > 10, "timeout must exceed 10 seconds")
    require(args.max_ontology_bytes > 0, "max ontology bytes must be positive")
    output = args.output.resolve()
    if args.resume:
        require(output.is_dir(), "resume output directory is missing")
        raw = output / "raw"
        require(raw.is_dir(), "resume raw directory is missing")
    else:
        output.mkdir(parents=True, exist_ok=False)
        raw = output / "raw"
        raw.mkdir()
    entries = read_catalog(fetch, archive_size)
    selection = track_selection(fetch, entries, args.start, args.limit)
    selection_path = output / "selection.json"
    rendered_selection = json.dumps(selection, indent=2) + "\n"
    if args.resume:
        require(selection_path.read_text(encoding="utf-8") == rendered_selection,
                "resume selection differs from authenticated archive")
    else:
        selection_path.write_text(rendered_selection, encoding="utf-8")
    if args.dry_run:
        report = {
            "status": "dry_run",
            "doi": DOI,
            "archive_name": ARCHIVE_NAME,
            "archive_size": archive_size,
            "archive_md5": ARCHIVE_MD5,
            "track": TRACK,
            "selected": len(selection),
            "selection_sha256": sha256_file(selection_path),
        }
        (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
        return 0

    exe = args.exe.resolve(strict=True)
    exe_sha256 = sha256_file(exe)
    state_path = output / "run-state.json"
    state = {
        "status": "running",
        "doi": DOI,
        "archive_name": ARCHIVE_NAME,
        "archive_size": archive_size,
        "archive_md5": ARCHIVE_MD5,
        "track": TRACK,
        "start": args.start,
        "limit": args.limit,
        "deadline_seconds": args.timeout,
        "max_ontology_bytes": args.max_ontology_bytes,
        "binary": str(exe),
        "binary_sha256": exe_sha256,
        "selection_sha256": sha256_file(selection_path),
    }
    if args.resume:
        prior_state = read_json(state_path)
        require(isinstance(prior_state, dict), "resume state is not an object")
        results = validate_resume_prefix(
            output, selection, prior_state, exe, exe_sha256, args
        )
    else:
        state_path.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
        results = []
    counts: Counter[str] = Counter(str(result["status"]) for result in results)
    started = time.time()
    ledger_mode = "a" if args.resume else "w"
    with (output / "results.jsonl").open(ledger_mode, encoding="utf-8") as stream:
        with tempfile.TemporaryDirectory(prefix="sroiq-ore2015-") as temporary:
            temporary_path = Path(temporary)
            for item in selection[len(results):]:
                filename = str(item["filename"])
                entry = entries[str(item["archive_name"])]
                result = dict(item)
                try:
                    data = fetch_entry(fetch, entry, args.max_ontology_bytes)
                    ontology_sha256 = sha256_bytes(data)
                    ontology = temporary_path / filename
                    ontology.write_bytes(data)
                    del data
                    try:
                        gate = run_gate(exe, ontology, filename, args.timeout)
                    finally:
                        ontology.unlink(missing_ok=True)
                    stdout = gate.pop("stdout")
                    stderr = gate.pop("stderr")
                    report_name = filename + ".report.md.gz"
                    stderr_name = filename + ".stderr.gz"
                    result.update(
                        gate,
                        ontology_sha256=ontology_sha256,
                        report_path=str(raw / report_name),
                        report_sha256=write_gzip(raw / report_name, stdout),
                        stderr_path=str(raw / stderr_name),
                        stderr_sha256=write_gzip(raw / stderr_name, stderr),
                        stderr_tail=stderr.decode("utf-8", errors="replace")[-2000:],
                    )
                except Exception as error:  # preserve every acquisition/runner failure
                    result.update(status="controller_error", detail=repr(error))
                counts[result["status"]] += 1
                results.append(result)
                stream.write(json.dumps(result) + "\n")
                stream.flush()
                print(
                    f"{len(results)}/{len(selection)} {result['status']}: {filename} "
                    f"({result.get('wall_seconds', 0):.3f}s)",
                    flush=True,
                )
    report = {
        "suite": "ORE 2015 DL classification official order sparse prefix",
        "doi": DOI,
        "record_id": RECORD_ID,
        "archive_name": ARCHIVE_NAME,
        "archive_size": archive_size,
        "archive_md5": ARCHIVE_MD5,
        "track": TRACK,
        "start": args.start,
        "limit": args.limit,
        "deadline_seconds": args.timeout,
        "max_ontology_bytes": args.max_ontology_bytes,
        "binary": str(exe),
        "binary_sha256": exe_sha256,
        "selection_sha256": sha256_file(selection_path),
        "results_sha256": sha256_file(output / "results.jsonl"),
        "counts": dict(counts),
        "all_pass": counts.get("pass", 0) == len(selection),
        "elapsed_seconds": time.time() - started,
        "results": results,
        "limitations": [
            "The deterministic prefix is one ORE DL classification sample, not all 1,920 ontologies.",
            "Inputs are materialized one at a time and deleted after evaluation.",
            "A pass requires native SROIQ plus required HermiT and Openllet agreement.",
            "Any additional installed reference is also included by reasoner-agreement.",
        ],
    }
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    state["status"] = "complete"
    state["report_sha256"] = sha256_file(output / "report.json")
    state["results_sha256"] = report["results_sha256"]
    state_path.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")
    return 0 if report["all_pass"] else 1


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exe", type=Path, help="release reasoner-agreement executable")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--limit", type=int, default=100)
    parser.add_argument("--timeout", type=float, default=180.0)
    parser.add_argument("--max-ontology-bytes", type=int, default=DEFAULT_MAX_ONTOLOGY_BYTES)
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument(
        "--resume",
        action="store_true",
        help="continue a run whose authenticated run-state and result prefix still verify",
    )
    args = parser.parse_args(argv)
    if args.dry_run and args.resume:
        parser.error("--dry-run and --resume are mutually exclusive")
    if not args.dry_run and args.exe is None:
        parser.error("--exe is required unless --dry-run is used")
    return args


def main() -> int:
    try:
        return run(parse_args(sys.argv[1:]))
    except (OSError, ValueError, KeyError, UnicodeError) as error:
        print(f"error: {error}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())

