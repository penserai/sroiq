import argparse
import http.client
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock


SPEC = importlib.util.spec_from_file_location("ore_sparse", Path(__file__).with_name("sparse.py"))
assert SPEC and SPEC.loader
sparse = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = sparse
SPEC.loader.exec_module(sparse)


class ResumePrefixTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.output = Path(self.temporary.name).resolve()
        (self.output / "raw").mkdir()
        self.exe = self.output / "worker"
        self.exe.write_bytes(b"worker-v1")
        self.selection = [
            {
                "rank": rank,
                "filename": f"ore_{rank}.owl",
                "archive_name": f"pool/{rank}",
                "compressed_size": 10 + rank,
                "uncompressed_size": 20 + rank,
                "crc32": f"{rank:08x}",
            }
            for rank in range(2)
        ]
        (self.output / "selection.json").write_text(
            json.dumps(self.selection, indent=2) + "\n", encoding="utf-8"
        )
        report = self.output / "raw" / "ore_0.owl.report.md.gz"
        stderr = self.output / "raw" / "ore_0.owl.stderr.gz"
        report.write_bytes(b"report")
        stderr.write_bytes(b"")
        result = dict(
            self.selection[0],
            status="pass",
            report_path=str(report),
            report_sha256=sparse.sha256_file(report),
            stderr_path=str(stderr),
            stderr_sha256=sparse.sha256_file(stderr),
        )
        (self.output / "results.jsonl").write_text(
            json.dumps(result) + "\n", encoding="utf-8"
        )
        self.args = argparse.Namespace(
            start=0, limit=2, timeout=180.0, max_ontology_bytes=1024
        )
        self.digest = sparse.sha256_file(self.exe)
        self.state = {
            "status": "running",
            "binary": str(self.exe),
            "binary_sha256": self.digest,
            "selection_sha256": sparse.sha256_file(self.output / "selection.json"),
            "start": 0,
            "limit": 2,
            "deadline_seconds": 180.0,
            "max_ontology_bytes": 1024,
        }

    def tearDown(self):
        self.temporary.cleanup()

    def validate(self):
        return sparse.validate_resume_prefix(
            self.output,
            self.selection,
            self.state,
            self.exe,
            self.digest,
            self.args,
        )

    def test_accepts_verified_strict_prefix(self):
        self.assertEqual(len(self.validate()), 1)

    def test_rejects_changed_binary_or_policy(self):
        self.state["binary_sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "binary identity"):
            self.validate()
        self.state["binary_sha256"] = self.digest
        self.args.timeout = 179.0
        with self.assertRaisesRegex(ValueError, "deadline"):
            self.validate()

    def test_rejects_changed_selection_or_artifact(self):
        self.selection[0]["crc32"] = "ffffffff"
        with self.assertRaisesRegex(ValueError, "changed crc32"):
            self.validate()
        self.selection[0]["crc32"] = "00000000"
        (self.output / "raw" / "ore_0.owl.report.md.gz").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "artifact identity"):
            self.validate()

    def test_rejects_complete_ledger(self):
        second = dict(self.selection[1], status="controller_error")
        with (self.output / "results.jsonl").open("a", encoding="utf-8") as stream:
            stream.write(json.dumps(second) + "\n")
        with self.assertRaisesRegex(ValueError, "already complete"):
            self.validate()

    def test_controller_signal_reaps_gate_process_group(self):
        worker = self.output / "blocking-worker"
        child_pid_path = self.output / "child.pid"
        worker.write_text(
            "#!/bin/sh\nsleep 60 &\necho $! > \"$ORE_TEST_CHILD_PID\"\nwait\n",
            encoding="utf-8",
        )
        worker.chmod(0o755)
        module_path = Path(sparse.__file__).resolve()
        code = f"""
import importlib.util, pathlib, sys
spec = importlib.util.spec_from_file_location('ore_sparse_signal', {str(module_path)!r})
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)
module.run_gate(pathlib.Path({str(worker)!r}), pathlib.Path('/dev/null'), 'signal', 60.0)
"""
        environment = os.environ.copy()
        environment["ORE_TEST_CHILD_PID"] = str(child_pid_path)
        controller = subprocess.Popen([sys.executable, "-c", code], env=environment)
        for _ in range(100):
            if child_pid_path.is_file():
                break
            time.sleep(0.01)
        self.assertTrue(child_pid_path.is_file(), "worker child did not start")
        child_pid = int(child_pid_path.read_text(encoding="utf-8"))
        controller.send_signal(signal.SIGTERM)
        self.assertEqual(controller.wait(timeout=5), 128 + signal.SIGTERM)
        for _ in range(100):
            try:
                os.kill(child_pid, 0)
            except ProcessLookupError:
                break
            time.sleep(0.01)
        else:
            self.fail("gate child survived controller termination")


class HttpRangeTests(unittest.TestCase):
    def test_incomplete_body_is_retried(self):
        start, end = 17, 23
        payload = b"success"

        class Response:
            status = 206
            headers = {
                "Content-Range": f"bytes {start}-{end}/{sparse.ARCHIVE_SIZE}"
            }

            def __enter__(self):
                return self

            def __exit__(self, *_):
                return False

            def read(self):
                return payload

        with (
            mock.patch.object(
                sparse.urllib.request,
                "urlopen",
                side_effect=[http.client.IncompleteRead(b"part", 3), Response()],
            ) as urlopen,
            mock.patch.object(sparse.time, "sleep") as sleep,
        ):
            self.assertEqual(sparse.http_range(start, end), payload)

        self.assertEqual(urlopen.call_count, 2)
        sleep.assert_called_once_with(1)

    def test_large_range_is_fetched_in_bounded_chunks(self):
        calls = []

        class Response:
            def __init__(self, start, end):
                self.start = start
                self.end = end
                self.status = 206
                self.headers = {
                    "Content-Range": f"bytes {start}-{end}/{sparse.ARCHIVE_SIZE}"
                }

            def __enter__(self):
                return self

            def __exit__(self, *_):
                return False

            def read(self):
                return bytes([self.start // sparse.HTTP_RANGE_CHUNK_BYTES]) * (
                    self.end - self.start + 1
                )

        def urlopen(request, timeout):
            self.assertEqual(timeout, 120)
            value = request.headers["Range"]
            start, end = map(int, value.removeprefix("bytes=").split("-"))
            calls.append((start, end))
            return Response(start, end)

        size = 2 * sparse.HTTP_RANGE_CHUNK_BYTES + 17
        with mock.patch.object(sparse.urllib.request, "urlopen", side_effect=urlopen):
            data = sparse.http_range(0, size - 1)

        self.assertEqual(
            calls,
            [
                (0, sparse.HTTP_RANGE_CHUNK_BYTES - 1),
                (
                    sparse.HTTP_RANGE_CHUNK_BYTES,
                    2 * sparse.HTTP_RANGE_CHUNK_BYTES - 1,
                ),
                (2 * sparse.HTTP_RANGE_CHUNK_BYTES, size - 1),
            ],
        )
        self.assertEqual(len(data), size)
        self.assertEqual(data[0], 0)
        self.assertEqual(data[sparse.HTTP_RANGE_CHUNK_BYTES], 1)
        self.assertEqual(data[-1], 2)


if __name__ == "__main__":
    unittest.main()
