"""Real Git transactions on disposable local bare remotes only.

Validator files in the fixture are explicit stubs testing orchestration, not
CNNA mathematical/replay validation. Never contact an actual GitHub remote.
"""
import concurrent.futures
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock
import uuid

import publication_queue as q


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], stderr=subprocess.PIPE).decode().strip()


def fixture_gate(mode, bad=False, mismatch=False):
    prefix, status = (("CNNA_EVENT_PUBLICATION ", "EVENT_ONLY_PASS") if mode == "events"
                      else ("CNNA_LOCAL_PUBLICATION ", "STATIC_PASS_ONLY"))
    return ("""import sys, json, subprocess\n"""
            """base=sys.argv[sys.argv.index('--base')+1]\n"""
            """target=sys.argv[sys.argv.index('--target')+1]\n"""
            """tree=subprocess.check_output(['git','rev-parse','HEAD^{tree}'],text=True).strip()\n"""
            """assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==target\n"""
            f"""print("FIXTURE ONLY — no production validation")\n"""
            f"""print({prefix!r}+json.dumps(dict(schema=1,base=base,target={'base' if mismatch else 'target'},tree=tree,status={status!r})))\n"""
            f"""sys.exit({7 if bad else 0})\n""").encode()


class QueueTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="cnna-queue-test-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.remote = self.root / "remote.git"
        self.repo = self.root / "author"
        self.other = self.root / "other"
        self.remote.mkdir(); self.repo.mkdir()
        git(self.remote, "init", "--bare", "--initial-branch=main")
        git(self.repo, "init", "--initial-branch=main")
        self.config(self.repo)
        (self.repo / "knowledge").mkdir()
        (self.repo / q.POLICY).write_bytes(q.encode(q.POLICY_ACTIVE))
        (self.repo / "knowledge/validate_event_publication.py").write_bytes(fixture_gate("events"))
        (self.repo / "knowledge/validate_publication.py").write_bytes(fixture_gate("full"))
        git(self.repo, "add", "."); git(self.repo,"commit","-m","fixture baseline")
        self.base = git(self.repo, "rev-parse", "HEAD")
        git(self.repo, "remote", "add", "origin", str(self.remote))
        git(self.repo, "push", "origin", "main")
        subprocess.run(["git","clone","-q",str(self.remote),str(self.other)],check=True)
        self.config(self.other)
        self.g = q.Git(self.repo)
        self.h = q.Git(self.other)

    def config(self, path):
        git(path, "config", "user.name", "Queue fixture")
        git(path, "config", "user.email", "queue-fixture@example.invalid")

    def main(self):
        return git(self.remote, "rev-parse", "refs/heads/main")

    def ctl(self):
        return git(self.remote, "rev-parse", q.CONTROL)

    def event(self, g, actor, base, **kw):
        ident = uuid.uuid4().hex
        e = {"id":ident,"actor":actor,"type":"change","state":"in_progress",
             "change_id":"CL-999", **kw}
        path = f"knowledge/events/{actor}/{ident}.json"
        return g.commit_files(base,{path:q.encode(e)},"fixture authored event"), path

    def request(self, g, actor, kind, base, target, slot=None, supersedes=None):
        return q.make_request(g,actor,kind,base,target,"fixture note",slot,supersedes,push=True)

    def prep_events(self, g=None):
        g = g or self.g
        target, path = self.event(g, "chatgpt", self.base)
        req = self.request(g,"chatgpt","events",self.base,target)
        q.begin(g,"events")
        q.append(g,req["ref"])
        q.seal(g)
        return target, req

    def full(self, actor="dot"):
        intent = self.request(self.g,actor,"full_intent",self.base,self.base)
        s = q.begin(self.g,"full",intent["ref"])
        return s["batch"], intent

    def test_inbox_concurrency_and_immutable_envelopes(self):
        a,_ = self.event(self.g,"chatgpt",self.base)
        b,_ = self.event(self.h,"claude",self.base)
        with concurrent.futures.ThreadPoolExecutor(2) as ex:
            ar = ex.submit(self.request,self.g,"chatgpt","events",self.base,a)
            br = ex.submit(self.request,self.h,"claude","events",self.base,b)
            x,y = ar.result(),br.result()
        self.assertEqual(self.main(), self.base)
        self.assertIn(x["ref"], self.g.remote_refs())
        self.assertIn(y["ref"], self.g.remote_refs())
        # A second create-only write cannot silently replace an existing inbox ref.
        with self.assertRaises(q.QueueError):
            self.g.cas(x["ref"],None,a)
        self.assertEqual(self.g.remote_refs()[x["ref"]],x["envelope"])

    def test_new_inbox_during_snapshot_is_deferred_not_a_conflict(self):
        target,_=self.event(self.h,"claude",self.base)
        original=self.g.remote_refs
        calls=0
        request=None
        def race():
            nonlocal calls, request
            calls+=1
            if calls==2:
                request=self.request(self.h,"claude","events",self.base,target)
            return original()
        self.g.remote_refs=race
        observed=self.g.snapshot()
        self.g.remote_refs=original
        self.assertNotIn(request["ref"],observed)
        self.assertIn(request["ref"],self.g.snapshot())
        self.assertEqual(self.main(),self.base)

    def test_batch_two_authors_and_queue_during_sealed_gate(self):
        a, pa = self.event(self.g,"chatgpt",self.base)
        r1 = self.request(self.g,"chatgpt","events",self.base,a)
        stale, _ = self.event(self.h,"claude",self.base)
        r2 = self.request(self.h,"claude","events",self.base,stale)
        q.begin(self.g,"events")
        q.append(self.g,r1["ref"])
        with self.assertRaisesRegex(q.QueueError,"NEEDS_REFRESH"):
            q.append(self.g,r2["ref"])
        # The original actor regenerates against the staged tip, not the publisher.
        self.h.snapshot()
        b,pb = self.event(self.h,"claude",a)
        r3 = self.request(self.h,"claude","events",a,b,supersedes=r2["request"]["ticket"])
        q.append(self.g,r3["ref"])
        c = q.seal(self.g)
        self.assertEqual(c["batch"]["tip"],b)
        self.assertEqual(self.main(),self.base)
        d,_ = self.event(self.g,"dot",self.base)
        later = self.request(self.g,"dot","events",self.base,d)
        with self.assertRaisesRegex(q.QueueError,"expected collecting"):
            q.append(self.g,later["ref"])
        # A brand-new ref arrives after the tested target has completed its
        # gate but before the final compare-and-swap. It must not invalidate it.
        late_target,_ = self.event(self.h,"dot",self.base)
        original_gate=q.run_gate
        late=None
        def arrival_during_gate(g, batch, log):
            nonlocal late
            result=original_gate(g,batch,log)
            late=self.request(self.h,"dot","events",self.base,late_target)
            return result
        with mock.patch.object(q,"run_gate",side_effect=arrival_during_gate):
            outcome = q.publish(self.g,self.root/"gate.log","fixture evidence inspection")
        self.assertEqual(outcome["main"],b)
        self.assertEqual(self.main(),b)
        self.assertEqual(self.g.parents(b),[a])
        self.assertTrue(self.g.has(b,pa) and self.g.has(b,pb))
        self.assertFalse(self.g.has(b,q.REQUEST))
        s = q.status(self.g)
        self.assertEqual(s["state"]["phase"],"idle")
        self.assertEqual(s["state"]["history"][-1]["gate_log_sha256"],
                         q.sha256((self.root/"gate.log").read_bytes()))
        self.assertTrue(any(x["ref"]==later["ref"] for x in s["pending"]))
        self.assertTrue(any(x["ref"]==late["ref"] for x in s["pending"]))

    def test_full_intent_fixes_base_and_wrong_actor_or_slot_rejected(self):
        b,_ = self.full()
        self.assertEqual(b["base"],self.base)
        other,_ = self.event(self.h,"claude",self.base)
        later = self.request(self.h,"claude","events",self.base,other)
        self.assertEqual(self.main(),self.base)
        target = self.g.commit_files(self.base,{"source.lean":b"fixture only\n"},"fixture full")
        bad = self.request(self.g,"chatgpt","full",self.base,target,slot=b["id"])
        with self.assertRaisesRegex(q.QueueError,"granted author"):
            q.append(self.g,bad["ref"])
        badslot=self.request(self.g,"dot","full",self.base,target,slot=uuid.uuid4().hex)
        with self.assertRaisesRegex(q.QueueError,"granted author"):
            q.append(self.g,badslot["ref"])
        good=self.request(self.g,"dot","full",self.base,target,slot=b["id"])
        q.append(self.g,good["ref"])
        with self.assertRaises(q.QueueError):
            q.append(self.g,later["ref"])
        q.seal(self.g)
        result=q.publish(self.g,self.root/"full.log","fixture only")
        self.assertEqual(result["main"],target)
        self.assertEqual(result["gate"]["status"],"STATIC_PASS_ONLY")

    def test_failed_gate_no_publish_and_abort(self):
        b,_=self.full()
        target=self.g.commit_files(self.base,{"knowledge/validate_publication.py":fixture_gate("full",bad=True)},"failing fixture")
        r=self.request(self.g,"dot","full",self.base,target,b["id"])
        q.append(self.g,r["ref"]);q.seal(self.g)
        old=self.ctl()
        with self.assertRaisesRegex(q.QueueError,"gate failed"):
            q.publish(self.g,self.root/"fail.log","fixture")
        self.assertTrue((self.root/"fail.log").exists())
        self.assertEqual(self.main(),self.base);self.assertEqual(self.ctl(),old)
        self.assertEqual(q.abort(self.g,"failed fixture")["phase"],"idle")

    def test_marker_mismatch_refused(self):
        b,_=self.full()
        target=self.g.commit_files(self.base,{"knowledge/validate_publication.py":fixture_gate("full",mismatch=True)},"wrong fixture marker")
        r=self.request(self.g,"dot","full",self.base,target,b["id"])
        q.append(self.g,r["ref"]);q.seal(self.g)
        with self.assertRaisesRegex(q.QueueError,"gate identity/status mismatch"):
            q.publish(self.g,self.root/"mismatch.log","fixture")
        self.assertEqual(self.main(),self.base)

    def test_atomic_fencing_with_abort(self):
        target,_=self.prep_events()
        old=self.ctl()
        # This object represents a stale coordinator's unpublished result; no fake PASS.
        new=self.g.commit_files(old,{"fixture.txt":b"stale coordinator\n"},"stale fixture")
        q.abort(self.h,"cancel while old coordinator is testing")
        after=self.ctl()
        with self.assertRaisesRegex(q.QueueError,"atomic publication not confirmed"):
            self.g.atomic_publish(old,new,self.base,target)
        self.assertEqual(self.main(),self.base)
        self.assertEqual(self.ctl(),after)

    def test_out_of_protocol_main_advance_fails_closed(self):
        _,_=self.prep_events()
        external,_=self.event(self.h,"claude",self.base)
        self.h.cas(q.MAIN,self.base,external) # deliberate disposable negative control only
        with self.assertRaisesRegex(q.QueueError,"main moved outside queue"):
            q.publish(self.g,self.root/"irrelevant.log","fixture")
        self.assertEqual(self.main(),external)
        self.assertEqual(q.abort(self.g,"main moved")["phase"],"idle")

    def test_draft_policy_blocks_coordinator(self):
        target=self.g.commit_files(self.base,{q.POLICY:q.encode(q.POLICY_DRAFT)},"draft fixture")
        self.g.cas(q.MAIN,self.base,target)
        with self.assertRaisesRegex(q.QueueError,"draft/inactive"):
            q.begin(self.g,"events")
        self.assertNotIn(q.CONTROL,self.g.remote_refs())

    def test_cross_actor_event_and_full_candidate_edit_rejected(self):
        target,_=self.event(self.g,"claude",self.base)
        with self.assertRaisesRegex(q.QueueError,"other actor"):
            self.request(self.g,"dot","events",self.base,target)
        target=self.g.commit_files(self.base,{"candidates/CL-1/"+uuid.uuid4().hex+"/P.lean":b"x"},"invalid fixture")
        with self.assertRaisesRegex(q.QueueError,"full requests may not edit candidate"):
            self.request(self.g,"dot","full",self.base,target,uuid.uuid4().hex)

    def test_staged_reservation_cannot_authorize_candidate(self):
        a,p=self.event(self.g,"chatgpt",self.base)
        r=self.request(self.g,"chatgpt","events",self.base,a)
        q.begin(self.g,"events");q.append(self.g,r["ref"])
        ident=Path(p).stem
        c=self.g.commit_files(a,{f"candidates/CL-999/{ident}/REPORT.md":b"draft"},"candidate fixture")
        rc=self.request(self.g,"chatgpt","events",a,c)
        with self.assertRaisesRegex(q.QueueError,"already published on canonical main"):
            q.append(self.g,rc["ref"])
        self.assertEqual(self.main(),self.base)

    def test_hold_refused_and_log_must_be_external(self):
        target=self.g.commit_files(self.base,{q.HOLD:b"fixture hold"},"hold fixture")
        self.g.cas(q.MAIN,self.base,target)
        with self.assertRaisesRegex(q.QueueError,"genuine publication hold"):
            q.begin(self.g,"events")
        self.assertNotIn(q.CONTROL,self.g.remote_refs())

    def test_collect_grants_full_then_prefers_waiting_event_batch(self):
        a,_ = self.event(self.g,"chatgpt",self.base)
        event=self.request(self.g,"chatgpt","events",self.base,a)
        intent=self.request(self.g,"dot","full_intent",self.base,self.base)
        v=q.collect(self.g,seal_when_ready=True)
        self.assertEqual(v["state"]["phase"],"collecting")
        b=v["state"]["batch"]
        self.assertEqual(b["intent"]["ref"],intent["ref"])
        self.assertEqual(b["tip"],self.base)
        self.assertEqual(self.main(),self.base)
        target=self.g.commit_files(self.base,{"source.txt":b"fixture"},"full fixture")
        r=self.request(self.g,"dot","full",self.base,target,b["id"])
        v=q.collect(self.g,seal_when_ready=True)
        self.assertEqual(v["state"]["phase"],"sealed")
        q.publish(self.g,self.root/"collected-full.log","fixture")
        refreshed,_=self.event(self.g,"chatgpt",target)
        self.request(self.g,"chatgpt","events",target,refreshed,
                     supersedes=event["request"]["ticket"])
        self.request(self.g,"claude","full_intent",target,target)
        v=q.collect(self.g,seal_when_ready=True)
        self.assertEqual(v["state"]["batch"]["mode"],"events")
        self.assertEqual(v["state"]["phase"],"sealed")
        q.publish(self.g,self.root/"collected-events.log","fixture")
        self.assertEqual(self.main(),refreshed)

    def test_aborted_full_intent_not_automatically_regranted(self):
        b,_=self.full()
        q.abort(self.g,"author released slot")
        result=q.collect(self.g)
        self.assertEqual(result["state"]["phase"],"idle")
        new=self.request(self.g,"dot","full_intent",self.base,self.base)
        v=q.collect(self.g)
        self.assertEqual(v["state"]["batch"]["intent"]["ref"],new["ref"])
        old=self.g.commit_files(self.base,{"source.txt":b"old slot"},"old fixture")
        r=self.request(self.g,"dot","full",self.base,old,b["id"])
        with self.assertRaisesRegex(q.QueueError,"granted author"):
            q.append(self.g,r["ref"])

    def test_atomic_stale_main_leaves_control_unchanged(self):
        target,_=self.prep_events()
        old=self.ctl()
        new=self.g.commit_files(old,{"fixture.txt":b"stale main"},"stale fixture")
        external,_=self.event(self.h,"dot",self.base)
        self.h.cas(q.MAIN,self.base,external)
        with self.assertRaisesRegex(q.QueueError,"atomic publication not confirmed"):
            self.g.atomic_publish(old,new,self.base,target)
        self.assertEqual(self.main(),external)
        self.assertEqual(self.ctl(),old)

    def test_gate_log_location_refused(self):
        _,_=self.prep_events()
        with self.assertRaisesRegex(q.QueueError,"outside publisher checkout"):
            q.publish(self.g,self.repo/"bad.log","fixture")
        self.assertEqual(self.main(),self.base)

    def test_duplicate_json_and_missing_final_marker(self):
        with self.assertRaisesRegex(q.QueueError,"duplicate JSON key"):
            q.read_json(b'{"schema":1,"schema":2}',"fixture")
        with self.assertRaisesRegex(q.QueueError,"missing/ambiguous"):
            q.marker(b"no marker\n","events",self.base,self.base,self.g.tree(self.base))


if __name__ == "__main__":
    unittest.main(verbosity=2)
