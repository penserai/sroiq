#!/usr/bin/env python3
"""Audit original W3C obligations; unknown, missing, timeout and wrong answers fail."""
import argparse
import concurrent.futures
import json
import math
import os
import signal
import subprocess
import time
from collections import Counter
from pathlib import Path

import prepare

WORKER_STATUSES = {"pass", "wrong_answer", "parse_error", "unsupported", "unknown", "engine_rejected"}
SEMANTIC_ANSWERS = {"CONSISTENCY": {"consistent", "inconsistent"},
                    "INCONSISTENCY": {"consistent", "inconsistent"},
                    "POSITIVE_ENTAILMENT": {"entailed", "not_entailed"},
                    "NEGATIVE_ENTAILMENT": {"entailed", "not_entailed"}}


def file_sha(path):
    # Streaming permits large executable artifacts without a second in-memory copy.
    import hashlib
    digest = hashlib.sha256()
    with open(path, "rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            digest.update(block)
    return digest.hexdigest()


def validate_job(job):
    prepare.require(json.loads(Path(job["job_path"]).read_text(encoding="utf-8")) == job,
                    "worker metadata changed")
    for part in ["premise", "conclusion"]:
        if job[part + "_path"]:
            prepare.require(file_sha(job[part + "_path"]) == job[part + "_sha256"], "original input changed")


def unique_object(pairs):
    value = {}
    for key, item in pairs:
        prepare.require(key not in value, "duplicate JSON key: " + key)
        value[key] = item
    return value


def decode_result(text, job):
    result = json.loads(text, object_pairs_hook=unique_object)
    prepare.require(isinstance(result, dict) and result.get("status") in WORKER_STATUSES,
                    "invalid worker status")
    prepare.require(isinstance(result.get("detail"), str), "worker detail must be a string")
    if result["status"] in {"pass", "wrong_answer"}:
        actual = result.get("actual")
        prepare.require(actual in SEMANTIC_ANSWERS[job["test_type"]], "missing or invalid semantic answer")
        computed = "pass" if actual == job["expected"] else "wrong_answer"
        prepare.require(result["status"] == computed, "status disagrees with the original expected answer")
    # Workers cannot overwrite the authenticated identity, expectations or measurements.
    return {key: result[key] for key in ["status", "detail", "actual", "parsed", "adapter"] if key in result}


def run_job(job, exe, executable_sha, raw, deadline):
    stem = Path(job["job_path"]).parent.name
    stdout, stderr = raw / (stem + ".stdout"), raw / (stem + ".stderr")
    base = {**job, "stdout_path": str(stdout), "stderr_path": str(stderr)}
    try:
        validate_job(job)
        prepare.require(file_sha(exe) == executable_sha, "worker executable changed")
    except (OSError, ValueError, KeyError) as error:
        return {**base, "status": "input_error", "detail": str(error)}
    started = time.monotonic()
    with stdout.open("wb") as out, stderr.open("wb") as err:
        child = subprocess.Popen([str(exe), job["job_path"]], stdout=out, stderr=err, start_new_session=True)
        try:
            code = child.wait(timeout=deadline)
            timed_out = False
        except subprocess.TimeoutExpired:
            # A descendant must not survive a stalled worker (including a nested JVM).
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            code = child.wait()
            timed_out = True
    base.update(wall_seconds=time.monotonic() - started, exit_code=code, deadline_seconds=deadline)
    try:
        validate_job(job)
        prepare.require(file_sha(exe) == executable_sha, "worker executable changed during evaluation")
    except (OSError, ValueError, KeyError) as error:
        return {**base, "status": "input_error", "detail": str(error)}
    if timed_out:
        return {**base, "status": "timeout", "detail": "hard deadline; worker process group killed and worker reaped"}
    if code != 0:
        return {**base, "status": "crash", "detail": stderr.read_text(errors="replace")[-5000:]}
    try:
        result = decode_result(stdout.read_text(encoding="utf-8"), job)
    except (ValueError, KeyError, TypeError) as error:
        return {**base, "status": "invalid_result", "detail": str(error)}
    return {**base, **result}


def summarize(results, jobs, unchanged, focused):
    prepare.require(jobs, "no selected obligations")
    identity = lambda job: (job["test_iri"], job["test_type"])
    expected, actual = [identity(job) for job in jobs], [identity(result) for result in results]
    complete = len(set(expected)) == len(expected) and sorted(actual) == sorted(expected)
    counts = Counter(result["status"] for result in results)
    passed = complete and unchanged and counts.get("pass", 0) == len(jobs)
    return {"counts": dict(counts), "selected_obligations": len(jobs), "completed_obligations": len(results),
            "exact_coverage": complete, "all_selected_pass": passed,
            "full_suite_pass": passed and not focused and len(jobs) == 350}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, required=True, help="output from prepare.py")
    parser.add_argument("--exe", type=Path, required=True, help="compiled official-owl2 worker")
    parser.add_argument("--output", type=Path, required=True, help="new evidence directory")
    parser.add_argument("--timeout", type=float, default=5.0)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--only", help="exact official identifier, focused reproduction only")
    args = parser.parse_args()
    prepare.require(math.isfinite(args.timeout) and args.timeout > 0 and args.workers > 0, "invalid resource limits")
    all_jobs = prepare.validated_jobs(args.corpus)
    jobs = [job for job in all_jobs if job["identifier"] == args.only] if args.only else all_jobs
    prepare.require(jobs, "unknown selected identifier")
    exe = args.exe.resolve(strict=True)
    executable_sha = file_sha(exe)
    args.output.mkdir(parents=True, exist_ok=False)
    output = args.output.resolve()
    raw = output / "raw"
    raw.mkdir()
    results, started = [], time.time()
    with (output / "results.jsonl").open("w", encoding="utf-8") as stream:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            futures = {pool.submit(run_job, job, exe, executable_sha, raw, args.timeout): job for job in jobs}
            for future in concurrent.futures.as_completed(futures):
                job = futures[future]
                try:
                    result = future.result()
                except Exception as error:
                    result = {**job, "status": "controller_error", "detail": repr(error)}
                results.append(result)
                stream.write(json.dumps(result) + "\n")
                stream.flush()
                if result["status"] != "pass":
                    print(f"{len(results)}/{len(jobs)} {result['status']}: {result['identifier']} "
                          f"[{result['test_type']}] {result.get('detail', '')[:160]}", flush=True)
    results.sort(key=lambda result: (result["identifier"], result["test_type"]))
    final_error = None
    try:
        prepare.require(file_sha(exe) == executable_sha, "worker executable changed")
        prepare.require(prepare.validated_jobs(args.corpus) == all_jobs, "official suite changed")
    except (OSError, ValueError, KeyError) as error:
        final_error = str(error)
    manifest_path = args.corpus / "manifest.json"
    report = {"suite": "W3C approved OWL2 DIRECT+DL; one original serialization per obligation",
              "source_url": prepare.URL, "archive_sha256": prepare.ARCHIVE_SHA256,
              "approved_records": 355, "selected_records_in_full_suite": 266, "full_suite_obligations": 350,
              **summarize(results, jobs, final_error is None, args.only is not None),
              "binary": str(exe), "binary_sha256": executable_sha, "identity_error": final_error,
              "controller_sha256": file_sha(Path(__file__)), "extractor_sha256": file_sha(Path(prepare.__file__)),
              "manifest_sha256": file_sha(manifest_path) if manifest_path.exists() else None,
              "started_unix_seconds": started, "elapsed_seconds": time.time() - started,
              "deadline_seconds": args.timeout, "concurrent_workers": args.workers,
              "limitations": ["Imports without an exact offline IRI mapping remain unsupported, never passes.",
                              "FUNCTIONAL preferred if complete; this is not exhaustive serialization conformance.",
                              "Anonymous conclusion graphs are reduced only when their tree-shaped existential form is representable by SROIQ concepts.",
                              "Conformance timings with concurrent jobs are not competitive performance measurements."],
              "results": results}
    prepare.write_json(output / "report.json", report)
    print(json.dumps({key: report[key] for key in ["counts", "all_selected_pass", "full_suite_pass",
                                                  "completed_obligations", "elapsed_seconds"]}, indent=2))
    return 0 if report["all_selected_pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
