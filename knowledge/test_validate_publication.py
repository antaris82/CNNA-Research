"""Negative controls and coverage checks for the local publication gate."""
import contextlib
import io
import subprocess
import unittest
from unittest.mock import patch

import validate_publication as p

BASE, TARGET, TREE = "1" * 40, "2" * 40, "3" * 40


def git(*args):
    return {("rev-parse", "--is-shallow-repository"): "false",
            ("replace", "-l"): "", ("rev-parse", BASE + "^{commit}"): BASE,
            ("rev-parse", TARGET + "^{commit}"): TARGET,
            ("rev-parse", "HEAD"): TARGET,
            ("ls-files", "-v"): "H build.py\nH knowledge/review.py",
            ("-c", "core.fsmonitor=false", "status", "--porcelain", "--untracked-files=all"): "",
            ("rev-parse", "HEAD^{tree}"): TREE,
            ("ls-tree", TARGET, "--", p.HOLD): "",
            ("diff", "--name-status", "--no-renames", BASE, TARGET, "--", "knowledge/events"): ""}[args]


class PublicationTests(unittest.TestCase):
    def test_exact_step_set_and_order(self):
        with patch.object(p.v, "git", side_effect=git), patch.object(p.v, "run") as run, contextlib.redirect_stdout(io.StringIO()) as out:
            result = p.validate(BASE, TARGET)
        calls = [c.args for c in run.call_args_list]
        self.assertEqual(calls[:2], [("git", "merge-base", "--is-ancestor", BASE, TARGET), ("git", "fsck", "--full", "--strict")])
        self.assertTrue(all(x[:4] == p.PY for x in calls[2:]))
        self.assertEqual([x[4:] for x in calls[2:]], [(x,) for x in p.TESTS] + [
            ("knowledge/task_workflow.py", "check-legacy-provenance"), ("knowledge/review.py", "rebuild"), ("knowledge/review.py", "conflicts", "--assert-clear"),
            ("build.py", "--verify-only"), ("knowledge/chatgpt_queue.py",)])
        self.assertEqual(result["status"], "STATIC_PASS_ONLY")
        self.assertEqual(result["tree"], TREE)
        self.assertEqual(result["python_child_flags"], ["-E", "-s", "-B"])
        self.assertIn("CNNA_LOCAL_PUBLICATION ", out.getvalue())

    def test_python_env_injection_refused(self):
        with patch.dict(p.os.environ, {"PYTHONPATH": "/tmp/shadow"}), patch.object(p.sys, "flags", type("F", (), {"optimize": 0, "ignore_environment": 0})()), patch.object(p.v, "run") as run, self.assertRaisesRegex(ValueError, "PYTHONPATH"):
            p.validate(BASE, TARGET)
        run.assert_not_called()

    def test_child_env_stripped(self):
        with patch.dict(p.os.environ, {"PYTHONSTARTUP": "/tmp/x"}), patch.object(p.sys, "flags", type("F", (), {"optimize": 0, "ignore_environment": 1})()), patch.object(p.v, "git", side_effect=git), patch.object(p.v, "run") as run, contextlib.redirect_stdout(io.StringIO()):
            p.validate(BASE, TARGET)
        for c in run.call_args_list[1:]:
            self.assertFalse([k for k in c.kwargs["env"] if k.startswith("PYTHON") and k not in p.PY_ENV_OK - {"PYTHONOPTIMIZE"}])

    def test_publication_hold_blocks(self):
        hold = lambda *a: "100644 blob " + "5" * 40 + "\t" + p.HOLD if a == ("ls-tree", TARGET, "--", p.HOLD) else git(*a)
        with patch.object(p.v, "git", side_effect=hold), patch.object(p.v, "run") as run, contextlib.redirect_stdout(io.StringIO()) as out, self.assertRaisesRegex(ValueError, "publication hold"):
            p.validate(BASE, TARGET)
        self.assertNotIn("CNNA_LOCAL_PUBLICATION", out.getvalue())
        self.assertEqual(run.call_count, 1)

    def test_published_events_append_only(self):
        key = ("diff", "--name-status", "--no-renames", BASE, TARGET, "--", "knowledge/events")
        for change in ("M\tknowledge/events/dot/a.json", "D\tknowledge/events/claude/b.json"):
            with self.subTest(change=change), patch.object(p.v, "git", side_effect=lambda *a: change if a == key else git(*a)), patch.object(p.v, "run"), self.assertRaisesRegex(ValueError, "append-only"):
                p.validate(BASE, TARGET)

    def test_invalid_sha(self):
        with patch.object(p.v, "run") as run, self.assertRaises(ValueError):
            p.validate("main", TARGET)
        run.assert_not_called()

    def test_dirty_or_wrong_head_or_shallow_or_replace(self):
        for key, bad in [(("-c", "core.fsmonitor=false", "status", "--porcelain", "--untracked-files=all"), "?? file"),
                         (("ls-files", "-v"), "h build.py"),
                         (("ls-files", "-v"), "S knowledge/chatgpt_queue.py"),
                         (("rev-parse", "HEAD"), BASE),
                         (("rev-parse", "--is-shallow-repository"), "true"),
                         (("replace", "-l"), BASE)]:
            with self.subTest(key=key), patch.object(p.v, "git", side_effect=lambda *a: bad if a == key else git(*a)), patch.object(p.v, "run") as run, self.assertRaises(ValueError):
                p.validate(BASE, TARGET)
            self.assertLessEqual(run.call_count, 1)

    def test_failure_no_pass(self):
        with patch.object(p.v, "git", side_effect=git), patch.object(p.v, "run", side_effect=[None, None, subprocess.CalledProcessError(1, "test")]) as run, contextlib.redirect_stdout(io.StringIO()) as out, self.assertRaises(subprocess.CalledProcessError):
            p.validate(BASE, TARGET)
        self.assertEqual(run.call_count, 3)
        self.assertNotIn("CNNA_LOCAL_PUBLICATION", out.getvalue())

    def test_tree_changed_after_step(self):
        trees = iter((TREE, "4" * 40))
        with patch.object(p.v, "git", side_effect=lambda *a: next(trees) if a == ("rev-parse", "HEAD^{tree}") else git(*a)), patch.object(p.v, "run"), contextlib.redirect_stdout(io.StringIO()) as out, self.assertRaisesRegex(ValueError, "tree changed"):
            p.validate(BASE, TARGET)
        self.assertNotIn("CNNA_LOCAL_PUBLICATION", out.getvalue())


if __name__ == "__main__":
    unittest.main()
