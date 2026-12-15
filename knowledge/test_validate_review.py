"""Regression checks for the shared validation wrapper."""
import contextlib
import io
import subprocess
import unittest
from unittest.mock import patch

import validate_review as v


class ValidationTests(unittest.TestCase):
    def test_actual_parser_requires_named_note(self):
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as exc:
            v.check_review_args("review", "chatgpt", "initial", "record", "P11", "rev", "submitted", "positional note")
        self.assertEqual(exc.exception.code, 2)

    def test_named_arguments(self):
        a = v.check_review_args(*v.review_args("chatgpt", "countercheck", "record", "P11", "rev", "confirmed", note="note", approval="event"))
        self.assertEqual((a.note, a.approval), ("note", "event"))
        a = v.check_review_args(*v.change_args("chatgpt", "CL-13", "verified", note="note", resolution_revision="digest"))
        self.assertEqual((a.note, a.resolution_revision), ("note", "digest"))

    def test_preflight_order(self):
        with patch.object(v, "_review") as r:
            v.preflight()
            self.assertEqual([x.args for x in r.call_args_list], [("rebuild",), ("conflicts", "--assert-clear")])

    def test_read_rebuild(self):
        with patch.object(v, "_review") as r:
            v.run_review("conflicts", "--assert-clear")
            self.assertEqual([x.args for x in r.call_args_list], [("rebuild",), ("conflicts", "--assert-clear")])

    def test_invalid_cli_never_runs(self):
        with patch.object(v, "_review") as r, contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            v.run_review("change", "chatgpt", "CL-13", "verified")
        r.assert_not_called()

    def test_failure_is_not_swallowed(self):
        with patch.object(v, "_review", side_effect=subprocess.CalledProcessError(1, ["review"])), patch.object(v, "run") as run:
            with self.assertRaises(subprocess.CalledProcessError):
                v.finalize()
            run.assert_not_called()

    def test_request_guard(self):
        with patch.dict(v.os.environ, {"GITHUB_ACTIONS": "false"}), patch.object(v, "run") as run:
            with self.assertRaisesRegex(ValueError, "disposable"):
                v.validate_request("0" * 40)
            run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
