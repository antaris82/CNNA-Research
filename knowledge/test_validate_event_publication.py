"""Structural controls for the reduced (event-only) publication tier, on real temporary Git repositories."""
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

import validate_event_publication as e

EID = ["a" * 32, "b" * 32, "c" * 32]
TASK, CLAIM = "CL-21", "d" * 32          # open claim: reservation event id == claim id
SEALED = "candidates/CL-20/" + "e" * 32   # sealed by event f*32
CDIR = f"candidates/{TASK}/{CLAIM}"


class Repo:
    def __init__(self, root):
        self.root = Path(root)
        env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@invalid",
                   GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@invalid")
        self.env = env
        self.git("init", "-q", "-b", "main")
        self.write("knowledge/events/dot/" + EID[0] + ".json", {"id": EID[0], "actor": "dot", "state": "in_progress", "change_id": "CL-99"})
        self.write("knowledge/events/dot/" + CLAIM + ".json", {"id": CLAIM, "actor": "dot", "state": "in_progress", "change_id": TASK})
        self.write("knowledge/events/dot/" + "e" * 32 + ".json", {"id": "e" * 32, "actor": "dot", "state": "in_progress", "change_id": "CL-20"})
        self.write("knowledge/events/dot/" + "f" * 32 + ".json", {"id": "f" * 32, "actor": "dot", "state": "candidate_ready", "change_id": "CL-20", "candidate_dir": SEALED})
        self.write(SEALED + "/MANIFEST.json", {"schema": 1})
        self.write("README.md", "x")
        self.base = self.commit("base")

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], text=True, env=self.env).strip()

    def write(self, path, content):
        p = self.root / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content if isinstance(content, str) else json.dumps(content))

    def commit(self, msg):
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", msg)
        return self.git("rev-parse", "HEAD")

    def event(self, i, actor="dot", **extra):
        self.write(f"knowledge/events/{actor}/{EID[i]}.json", dict(id=EID[i], actor=actor, **extra))

    def classify(self, head=None):
        return e.classify(self.root, self.base, head or self.git("rev-parse", "HEAD"))


class EventTierTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.r = Repo(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def reject(self, pattern):
        with self.assertRaisesRegex(ValueError, pattern):
            self.r.classify()

    def test_event_only_accepted(self):
        self.r.event(1, state="in_progress")
        self.r.commit("reserve")
        self.r.event(2, actor="claude", state="approved")
        self.r.commit("review")
        s = self.r.classify()
        self.assertEqual((s["events"], s["candidates"], s["hold"]), (2, [], False))

    def test_new_candidate_bound_to_event_accepted(self):
        self.r.write(CDIR + "/MANIFEST.json", {"schema": 1})
        self.r.write(CDIR + "/REPORT.md", "r")
        self.r.event(1, state="candidate_ready", candidate_dir=CDIR)
        self.r.commit("submit")
        self.assertEqual(self.r.classify()["candidates"], [CDIR])

    def test_modified_event_rejected(self):
        self.r.event(0, state="partial")
        self.r.commit("rewrite history")
        self.reject("only additions")

    def test_deleted_event_rejected(self):
        self.r.git("rm", "-q", f"knowledge/events/dot/{EID[0]}.json")
        self.r.commit("delete")
        self.reject("only additions")

    def test_other_path_rejected(self):
        self.r.event(1, state="in_progress")
        self.r.write("knowledge/review.py", "print()")
        self.r.commit("sneak code")
        self.reject("not allowed in the event-only tier")

    def test_bad_event_name_rejected(self):
        self.r.write("knowledge/events/dot/NOT-HEX.json", {})
        self.r.commit("bad name")
        self.reject("not allowed")

    def test_executable_or_symlink_rejected(self):
        self.r.event(1, state="in_progress")
        os.chmod(self.r.root / f"knowledge/events/dot/{EID[1]}.json", 0o755)
        self.r.commit("exec")
        self.reject("regular non-executable")

    def test_symlink_rejected(self):
        os.makedirs(self.r.root / CDIR)
        os.symlink("/etc/passwd", self.r.root / CDIR / "x.log")
        self.r.event(1, state="candidate_ready", candidate_dir=CDIR)
        self.r.commit("symlink")
        self.reject("regular non-executable")

    def test_checkpoint_drafts_accepted(self):
        self.r.write(CDIR + "/PROGRESS.md", "draft 1")
        self.r.write(CDIR + "/A.lean", "x")
        self.r.commit("checkpoint 1")
        self.r.write(CDIR + "/PROGRESS.md", "draft 2")
        self.r.git("rm", "-q", CDIR + "/A.lean")
        self.r.commit("checkpoint 2")
        s = self.r.classify()
        self.assertEqual((s["events"], s["candidates"]), (0, [CDIR]))

    def test_addition_to_sealed_candidate_rejected(self):
        self.r.write(SEALED + "/extra.log", "x")
        self.r.commit("append to sealed")
        self.reject("sealed candidates are immutable")

    def test_change_after_seal_in_same_range_rejected(self):
        self.r.write(CDIR + "/MANIFEST.json", {"schema": 1})
        self.r.event(1, state="candidate_ready", candidate_dir=CDIR)
        self.r.commit("submit")
        self.r.write(CDIR + "/MANIFEST.json", {"schema": 2})
        self.r.commit("tamper after seal")
        self.reject("sealed candidates are immutable")

    def test_event_naming_sealed_dir_rejected(self):
        self.r.event(1, state="partial", candidate_dir=SEALED)
        self.r.commit("re-seal")
        self.reject("already sealed")

    def test_review_event_on_sealed_dir_accepted(self):
        self.r.event(1, actor="claude", state="candidate_verified", candidate_dir=SEALED)
        self.r.commit("review")
        self.assertEqual(self.r.classify()["events"], 1)

    def test_sealing_unreserved_dir_rejected(self):
        self.r.event(1, state="candidate_ready", candidate_dir="candidates/CL-21/" + "9" * 32)
        self.r.commit("seal unreserved")
        self.reject("not an open claim directory")

    def test_unreserved_candidate_rejected(self):
        self.r.write("candidates/CL-21/" + "9" * 32 + "/MANIFEST.json", {"schema": 1})
        self.r.commit("orphan candidate")
        self.reject("no in_progress reservation")

    def test_claim_of_other_task_rejected(self):
        self.r.write("candidates/CL-22/" + CLAIM + "/MANIFEST.json", {"schema": 1})
        self.r.commit("wrong task")
        self.reject("no in_progress reservation")

    def test_candidate_with_wrong_state_rejected(self):
        self.r.write(CDIR + "/MANIFEST.json", {"schema": 1})
        self.r.event(1, state="closed", candidate_dir=CDIR)
        self.r.commit("wrong state")
        self.reject("unsealed candidate with state")

    def test_merge_commit_rejected(self):
        self.r.git("checkout", "-q", "-b", "side")
        self.r.event(1, state="in_progress")
        self.r.commit("side")
        self.r.git("checkout", "-q", "main")
        self.r.event(2, state="in_progress")
        self.r.commit("main")
        self.r.git("merge", "-q", "--no-edit", "side")
        self.reject("exactly one parent")

    def test_hold_alone_accepted_then_blocks(self):
        self.r.write(e.HOLD, {"schema": 1})
        hold = self.r.commit("hold")
        self.assertTrue(self.r.classify()["hold"])
        self.r.base = hold
        self.r.event(1, state="in_progress")
        self.r.commit("after hold")
        self.reject("publication hold is active")

    def test_hold_with_other_files_rejected(self):
        self.r.write(e.HOLD, {"schema": 1})
        self.r.event(1, state="in_progress")
        self.r.commit("hold plus event")
        self.reject("added alone")

    def test_non_ancestor_base_rejected(self):
        self.r.event(1, state="in_progress")
        head = self.r.commit("x")
        self.r.base, other = head, self.r.base
        with self.assertRaises(subprocess.CalledProcessError):
            e.classify(self.r.root, head, other)


if __name__ == "__main__":
    unittest.main()
