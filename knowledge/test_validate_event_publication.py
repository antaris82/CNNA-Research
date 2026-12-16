"""Structural controls for the reduced (event-only) publication tier, on real temporary Git repositories."""
import json
import hashlib
from unittest.mock import patch
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

import validate_event_publication as e
import validate_hold_publication as h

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
        self.active = {(TASK, CLAIM): "dot"}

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
        with patch.object(e, "active_claims_at", return_value=self.active):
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

    def hold_record(self, **overrides):
        self.log = b"review.py rebuild failed: invalid event\n"
        return dict(schema=1, failed_commit=self.r.base, tree=self.r.git("rev-parse", self.r.base + "^{tree}"),
                    failed_step="knowledge/review.py rebuild", log_sha256=hashlib.sha256(self.log).hexdigest(),
                    actor="claude", note="replay failed", exit_code=1, **overrides)

    def test_hold_independent_then_blocks(self):
        self.r.write("knowledge/review.py", "raise RuntimeError('broken replay')")
        self.r.base = self.r.commit("broken main")
        self.r.write(e.HOLD, self.hold_record())
        hold = self.r.commit("hold")
        self.assertEqual(h.check(self.r.root, self.r.base, hold, self.log)["status"], "HOLD_PUBLICATION_PASS")
        self.reject("dedicated hold")
        self.r.base = hold
        self.r.event(1, state="in_progress")
        self.r.commit("after hold")
        self.reject("publication hold is active")

    def test_hold_with_other_files_rejected(self):
        self.r.write(e.HOLD, self.hold_record())
        self.r.event(1, state="in_progress")
        head = self.r.commit("hold plus event")
        with self.assertRaisesRegex(ValueError, "sole changed path"):
            h.check(self.r.root, self.r.base, head, self.log)

    def test_hold_invalid_content(self):
        valid = self.hold_record()
        for field, value in [("actor", "dot"), ("tree", "0" * 40), ("failed_commit", "0" * 40),
                             ("log_sha256", "0" * 64), ("exit_code", 0), ("schema", True)]:
            with self.subTest(field=field), self.assertRaises(ValueError):
                h.validate_record(dict(valid, **{field: value}), self.r.base, valid["tree"], self.log)
        self.r.write(e.HOLD, "not JSON")
        head = self.r.commit("invalid hold")
        with self.assertRaises(ValueError):
            h.check(self.r.root, self.r.base, head, self.log)

    def hold_commit(self, content, mode=None):
        self.r.write(e.HOLD, content)
        if mode:
            os.chmod(self.r.root / e.HOLD, mode)
        return self.r.commit("hold")

    def test_hold_extra_field_rejected(self):
        with self.assertRaisesRegex(ValueError, "invalid hold schema fields"):
            h.validate_record(dict(self.hold_record(), extra=1), self.r.base,
                              self.r.git("rev-parse", self.r.base + "^{tree}"), self.log)

    def test_hold_not_direct_child_rejected(self):
        self.r.event(1, state="in_progress")
        self.r.commit("intermediate")
        head = self.hold_commit(self.hold_record())
        with self.assertRaisesRegex(ValueError, "one direct child"):
            h.check(self.r.root, self.r.base, head, self.log)

    def test_hold_executable_rejected(self):
        head = self.hold_commit(self.hold_record(), mode=0o755)
        with self.assertRaisesRegex(ValueError, "regular non-executable"):
            h.check(self.r.root, self.r.base, head, self.log)

    def test_hold_success_marker_in_log_rejected(self):
        rec = self.hold_record()
        self.log = b"CNNA_LOCAL_PUBLICATION {}\n"
        rec["log_sha256"] = hashlib.sha256(self.log).hexdigest()
        head = self.hold_commit(rec)
        with self.assertRaisesRegex(ValueError, "successful gate marker"):
            h.check(self.r.root, self.r.base, head, self.log)

    def test_hold_duplicate_key_rejected(self):
        body = json.dumps(self.hold_record())
        head = self.hold_commit(body[:-1] + ', "actor": "claude"}')
        with self.assertRaisesRegex(ValueError, "duplicate hold key"):
            h.check(self.r.root, self.r.base, head, self.log)

    def test_submission_by_other_actor_rejected(self):
        self.r.write(CDIR + "/MANIFEST.json", {"schema": 1})
        self.r.event(1, actor="claude", state="candidate_ready", candidate_dir=CDIR)
        self.r.commit("foreign submission")
        self.reject("author differs from active assignee")

    def test_reservation_actor_mismatch_rejected(self):
        self.r.write("knowledge/events/dot/" + CLAIM + ".json",
                     {"id": CLAIM, "actor": "claude", "state": "in_progress", "change_id": TASK})
        self.r.base = self.r.commit("inconsistent reservation")
        self.r.write(CDIR + "/PROGRESS.md", "x")
        self.r.commit("checkpoint")
        self.reject("no in_progress reservation")

    def test_abandoned_claim_rejected(self):
        self.r.active = {}
        self.r.write(CDIR + "/old-draft", "not active")
        self.r.commit("abandoned claim edit")
        self.reject("no in_progress reservation")

    def test_replaced_claim_rejected(self):
        self.r.active = {(TASK, "9" * 32): "dot"}
        self.r.write(CDIR + "/old-draft", "not active")
        self.r.commit("old claim edit")
        self.reject("no in_progress reservation")

    def test_non_ancestor_base_rejected(self):
        self.r.event(1, state="in_progress")
        head = self.r.commit("x")
        self.r.base, other = head, self.r.base
        with self.assertRaises(subprocess.CalledProcessError):
            e.classify(self.r.root, head, other)


if __name__ == "__main__":
    unittest.main()
