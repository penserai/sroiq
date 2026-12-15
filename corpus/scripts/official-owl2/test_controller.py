#!/usr/bin/env python3
"""Offline controller checks; set OFFICIAL_OWL2_ARCHIVE for original-suite checks.

Run: python3 -m unittest discover -s sroiq/corpus/scripts/official-owl2 -v
The optional archive tests authenticate all 350 obligations against the pinned
W3C bytes. Synthetic workers below test failure handling, never conformance.
"""
import json
import os
import signal
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

import prepare
import run as controller


def semantic_job(kind="CONSISTENCY"):
    return {
        "test_iri": "urn:controller-test:one",
        "identifier": "controller-unit-test",
        "test_type": kind,
        "expected": {"CONSISTENCY": "consistent", "INCONSISTENCY": "inconsistent",
                     "POSITIVE_ENTAILMENT": "entailed", "NEGATIVE_ENTAILMENT": "not_entailed"}[kind],
    }


class WorkerProtocolTests(unittest.TestCase):
    def test_controller_derives_verdict_for_every_semantic_task(self):
        for kind, alternatives in controller.SEMANTIC_ANSWERS.items():
            job = semantic_job(kind)
            for actual in alternatives:
                expected_status = "pass" if actual == job["expected"] else "wrong_answer"
                result = {"status": expected_status, "actual": actual, "detail": "evaluated"}
                self.assertEqual(controller.decode_result(json.dumps(result), job), result)
                result["status"] = "wrong_answer" if expected_status == "pass" else "pass"
                with self.assertRaises(ValueError):
                    controller.decode_result(json.dumps(result), job)

    def test_malformed_or_ambiguous_results_cannot_pass(self):
        examples = ["", "null", "[]", "{}", "not json", "{}\n{}",
                    '{"status":"pass","detail":"no answer"}',
                    '{"status":"pass","actual":"entailed","detail":"wrong task"}',
                    '{"status":"pass","actual":"consistent","detail":null}',
                    '{"status":"unknown","status":"pass","actual":"consistent","detail":"ambiguous"}']
        for text in examples:
            with self.subTest(text=text), self.assertRaises((ValueError, TypeError, KeyError)):
                controller.decode_result(text, semantic_job())

    def test_unknown_and_unsupported_remain_failures_even_with_matching_actual(self):
        for status in ["unknown", "unsupported", "parse_error", "engine_rejected"]:
            job = semantic_job()
            decoded = controller.decode_result(json.dumps({"status": status, "actual": "consistent", "detail": "incomplete"}), job)
            summary = controller.summarize([{**job, **decoded}], [job], True, False)
            self.assertFalse(summary["all_selected_pass"])
            self.assertFalse(summary["full_suite_pass"])

    def test_worker_cannot_replace_identity_expectation_or_measurements(self):
        decoded = controller.decode_result(json.dumps({
            "status": "pass", "actual": "consistent", "detail": "ok",
            "test_iri": "urn:forged", "expected": "inconsistent", "wall_seconds": 0,
            "premise_sha256": "forged", "binary_sha256": "forged",
        }), semantic_job())
        self.assertEqual(set(decoded), {"status", "actual", "detail"})

    def test_coverage_rejects_empty_missing_extra_duplicate_and_changed_results(self):
        first = semantic_job()
        second = {**first, "test_iri": "urn:controller-test:two"}
        results = [{**job, "status": "pass"} for job in [first, second]]
        with self.assertRaises(ValueError):
            controller.summarize([], [], True, False)
        for bad in [[], results[:1], results + results[:1], [results[0], results[0]],
                    [{**results[0], "test_type": "INCONSISTENCY"}, results[1]]]:
            with self.subTest(bad=bad):
                self.assertFalse(controller.summarize(bad, [first, second], True, False)["all_selected_pass"])
        self.assertFalse(controller.summarize(results, [first, first], True, False)["all_selected_pass"])
        self.assertFalse(controller.summarize(results, [first, second], False, False)["all_selected_pass"])
        self.assertTrue(controller.summarize(results, [first, second], True, False)["all_selected_pass"])
        self.assertFalse(controller.summarize(results, [first, second], True, False)["full_suite_pass"])

    def test_focused_or_incomplete_suite_never_claims_full_suite_pass(self):
        jobs = [{**semantic_job(), "test_iri": f"urn:test:{index}"} for index in range(350)]
        results = [{**job, "status": "pass"} for job in jobs]
        self.assertTrue(controller.summarize(results, jobs, True, False)["full_suite_pass"])
        self.assertFalse(controller.summarize(results, jobs, True, True)["full_suite_pass"])


class WorkerExecutionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="sroiq-controller-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.raw = self.root / "raw"
        self.raw.mkdir()
        source = self.root / "premise.ofn"
        source.write_text("Ontology()\n", encoding="utf-8")
        self.job = {**semantic_job(), "job_path": str(self.root / "job.json"),
                    "premise_path": str(source), "premise_sha256": prepare.sha(source.read_bytes()),
                    "conclusion_path": None, "conclusion_sha256": None}
        prepare.write_json(Path(self.job["job_path"]), self.job)

    def worker(self, body):
        path = self.root / "worker.py"
        path.write_text(f"#!{sys.executable}\n" + body + "\n", encoding="utf-8")
        path.chmod(0o700)
        return path

    def execute(self, body, timeout=2):
        exe = self.worker(body)
        return controller.run_job(self.job, exe, controller.file_sha(exe), self.raw, timeout)

    def test_success_retains_raw_output_and_nonzero_exit_fails(self):
        result = self.execute('print(\'{"status":"pass","actual":"consistent","detail":"ok"}\')')
        self.assertEqual(result["status"], "pass")
        self.assertEqual(result["exit_code"], 0)
        self.assertEqual(json.loads(Path(result["stdout_path"]).read_text())["actual"], "consistent")
        result = self.execute('import sys\nprint("intentional error", file=sys.stderr)\nsys.exit(4)')
        self.assertEqual(result["status"], "crash")
        self.assertEqual(result["exit_code"], 4)
        self.assertIn("intentional error", result["detail"])

    def test_missing_or_tampered_input_and_job_fail_before_worker_runs(self):
        exe = self.worker('raise AssertionError("must not run")')
        digest = controller.file_sha(exe)
        source = Path(self.job["premise_path"])
        original = source.read_bytes()
        for replacement in [None, b"Ontology(Declaration(Class(<urn:altered>)))"]:
            if replacement is None:
                source.unlink()
            else:
                source.write_bytes(replacement)
            result = controller.run_job(self.job, exe, digest, self.raw, 1)
            self.assertEqual(result["status"], "input_error")
            source.write_bytes(original)
        prepare.write_json(Path(self.job["job_path"]), {**self.job, "expected": "inconsistent"})
        self.assertEqual(controller.run_job(self.job, exe, digest, self.raw, 1)["status"], "input_error")

    def test_input_or_executable_change_during_evaluation_overrides_a_claimed_pass(self):
        answer = 'print(\'{"status":"pass","actual":"consistent","detail":"ok"}\')'
        result = self.execute(
            'import json,sys\nfrom pathlib import Path\n'
            'job=json.loads(Path(sys.argv[1]).read_text())\n'
            'Path(job["premise_path"]).write_text("changed")\n' + answer)
        self.assertEqual(result["status"], "input_error")
        Path(self.job["premise_path"]).write_text("Ontology()\n", encoding="utf-8")
        result = self.execute('from pathlib import Path\nPath(__file__).write_text("changed")\n' + answer)
        self.assertEqual(result["status"], "input_error")

    def test_unknown_and_invalid_worker_json_fail_without_becoming_crashes(self):
        for text, expected in [('not json', "invalid_result"),
                               ('{"status":"unknown","detail":"budget"}', "unknown"),
                               ('{"status":"pass","actual":"inconsistent","detail":"lie"}', "invalid_result")]:
            result = self.execute("print(" + repr(text) + ")")
            self.assertEqual(result["status"], expected)

    @unittest.skipUnless(os.name == "posix", "process-group cancellation requires POSIX")
    def test_deadline_kills_nested_child_before_it_can_write_a_delayed_marker(self):
        marker, pidfile = self.root / "escaped-child", self.root / "child.pid"
        # Synchronize startup before exercising the running worker's 300 ms
        # deadline. A fresh executable can take longer than that to launch on
        # macOS; killing it earlier would never test descendant cancellation.
        # This test-only Popen wrapper does not change the production deadline.
        real_popen = controller.subprocess.Popen

        def start_ready_worker(*args, **kwargs):
            child = real_popen(*args, **kwargs)
            ready_deadline = time.monotonic() + 1.5
            while not pidfile.exists() and child.poll() is None and time.monotonic() < ready_deadline:
                time.sleep(0.005)
            if not pidfile.exists():
                os.killpg(child.pid, signal.SIGKILL)
                child.wait()
                self.fail("nested child did not start within the separate startup limit")
            return child

        with mock.patch.object(controller.subprocess, "Popen", side_effect=start_ready_worker):
            result = self.execute(
                "import os,time\n"
                "if os.fork() == 0:\n"
                f"    with open({str(pidfile)!r},'w') as f: f.write(str(os.getpid()))\n"
                "    time.sleep(0.7)\n"
                f"    with open({str(marker)!r},'w') as f: f.write('escaped')\n"
                "    time.sleep(10)\n"
                "time.sleep(20)", timeout=0.3)
        self.assertEqual(result["status"], "timeout")
        self.assertTrue(pidfile.exists(), "nested child must have actually started")
        pid = int(pidfile.read_text())
        # Always attempt cleanup if this regression fails on a broken controller.
        def cleanup_child():
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        self.addCleanup(cleanup_child)
        time.sleep(0.7)
        self.assertFalse(marker.exists(), "descendant survived the controller deadline")
        self.assertLess(result["wall_seconds"], 2)


@unittest.skipUnless(os.environ.get("OFFICIAL_OWL2_ARCHIVE"), "set OFFICIAL_OWL2_ARCHIVE to test the pinned original corpus")
class PinnedOriginalCorpusTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp = tempfile.TemporaryDirectory(prefix="sroiq-original-corpus-test-")
        cls.addClassCleanup(cls.temp.cleanup)
        cls.root = Path(cls.temp.name) / "corpus"
        cls.raw = Path(os.environ["OFFICIAL_OWL2_ARCHIVE"]).read_bytes()
        cls.manifest = prepare.materialize(cls.raw, cls.root)

    def test_original_archive_defines_exact_denominator_and_every_expectation(self):
        jobs = prepare.validated_jobs(self.root)
        self.assertEqual(prepare.sha(self.raw), prepare.ARCHIVE_SHA256)
        self.assertEqual(len(self.manifest["all_approved_records"]), 355)
        self.assertEqual(sum(record["selected"] for record in self.manifest["all_approved_records"]), 266)
        self.assertEqual(len(jobs), 350)
        self.assertEqual(len({(job["test_iri"], job["test_type"]) for job in jobs}), 350)
        expected = {kind: answer for kind, answer in prepare.TYPES.values()}
        self.assertTrue(all(job["expected"] == expected[job["test_type"]] for job in jobs))

    def test_missing_corpus_or_altered_original_archive_is_rejected(self):
        with self.assertRaises(OSError):
            prepare.validated_jobs(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "SHA256"):
            prepare.describe_archive(self.raw + b"\n")

    def test_deleting_or_tampering_any_authenticated_layer_fails_validation(self):
        job = self.manifest["jobs"][0]
        paths = [self.root / "approved-all.rdf", self.root / "manifest.json",
                 Path(job["job_path"]), Path(job["premise_path"]),
                 Path(job["job_path"]).parent / "type.txt"]
        for path in paths:
            original = path.read_bytes()
            try:
                for replacement in [None, b"tampered"]:
                    if replacement is None:
                        path.unlink()
                    else:
                        path.write_bytes(replacement)
                    with self.subTest(path=path.name, replacement=replacement), self.assertRaises((OSError, ValueError)):
                        prepare.validated_jobs(self.root)
                    path.write_bytes(original)
            finally:
                path.write_bytes(original)

    def test_manifest_cannot_change_expectations_drop_jobs_or_duplicate_jobs(self):
        path = self.root / "manifest.json"
        original = path.read_bytes()
        for mutation in ["expectation", "missing", "duplicate", "coverage"]:
            manifest = json.loads(original)
            if mutation == "expectation":
                manifest["jobs"][0]["expected"] = "forged"
            elif mutation == "missing":
                manifest["jobs"].pop()
            elif mutation == "duplicate":
                manifest["jobs"][-1] = manifest["jobs"][0]
            else:
                manifest["semantic_obligations"] = 349
            try:
                prepare.write_json(path, manifest)
                with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                    prepare.validated_jobs(self.root)
            finally:
                path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
