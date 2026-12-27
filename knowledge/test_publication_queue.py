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
        (self.repo / "knowledge/BASELINE.json").write_bytes(b"fixture baseline\n")
        (self.repo / "knowledge/publication_queue.py").write_bytes(Path(q.__file__).read_bytes())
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
        target = self.g.commit_files(self.base,{"Research/source.lean":b"fixture only\n"},"fixture full")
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

    def baseline_update(self, files):
        target = self.g.commit_files(self.base, files, "trusted fixture setup")
        self.g.cas(q.MAIN, self.base, target)
        self.base = target
        self.h.snapshot()

    def test_failed_gate_no_publish_and_abort(self):
        self.baseline_update({"knowledge/validate_publication.py":fixture_gate("full",bad=True)})
        b,_=self.full()
        target=self.g.commit_files(self.base,{"Research/source.lean":b"x"},"failing fixture")
        r=self.request(self.g,"dot","full",self.base,target,b["id"])
        q.append(self.g,r["ref"]);q.seal(self.g)
        old=self.ctl()
        with self.assertRaisesRegex(q.QueueError,"gate failed"):
            q.publish(self.g,self.root/"fail.log","fixture")
        self.assertTrue((self.root/"fail.log").exists())
        self.assertEqual(self.main(),self.base);self.assertEqual(self.ctl(),old)
        self.assertEqual(q.abort(self.g,"failed fixture")["phase"],"idle")

    def test_marker_mismatch_refused(self):
        self.baseline_update({"knowledge/validate_publication.py":fixture_gate("full",mismatch=True)})
        b,_=self.full()
        target=self.g.commit_files(self.base,{"Research/source.lean":b"x"},"wrong fixture marker")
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

    def test_collect_ready_full_then_prefers_waiting_event_batch(self):
        a,_ = self.event(self.g,"chatgpt",self.base)
        event=self.request(self.g,"chatgpt","events",self.base,a)
        target=self.g.commit_files(self.base,{"Research/source.txt":b"fixture"},"full fixture")
        r=self.request(self.g,"dot","full",self.base,target)
        v=q.collect(self.g,seal_when_ready=True)
        self.assertEqual(v["state"]["phase"],"sealed")
        self.assertEqual(v["state"]["batch"]["tip"],target)
        self.assertEqual(self.main(),self.base)
        q.publish(self.g,self.root/"collected-full.log","fixture")
        refreshed,_=self.event(self.g,"chatgpt",target)
        self.request(self.g,"chatgpt","events",target,refreshed,
                     supersedes=event["request"]["ticket"])
        second=self.g.commit_files(target,{"Research/source2.txt":b"fixture"},"second full")
        self.request(self.g,"claude","full",target,second)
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
        v=q.begin(self.g, "full", new["ref"])
        self.assertEqual(v["batch"]["intent"]["ref"],new["ref"])
        old=self.g.commit_files(self.base,{"Research/source.txt":b"old slot"},"old fixture")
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

    def test_disjoint_siblings_compose_and_fresh_clone_recovers(self):
        a, pa = self.event(self.g, "claude", self.base, change_id="CL-1")
        b, pb = self.event(self.h, "chatgpt", self.base, change_id="CL-2")
        ar = self.request(self.g, "claude", "events", self.base, a)
        br = self.request(self.h, "chatgpt", "events", self.base, b)
        q.begin(self.g, "events"); q.append(self.g, ar["ref"])
        state = q.append(self.g, br["ref"])
        tip = state["batch"]["tip"]
        self.assertNotEqual(tip, b)
        self.assertEqual(self.g.file(tip, pb), self.h.file(b, pb))
        self.assertEqual(self.g.file(tip, pa), self.g.file(a, pa))
        # Control must keep composed commits reachable on other machines.
        q.seal(self.h)
        result = q.publish(self.h, self.root/"composed.log", "fixture")
        self.assertEqual(result["main"], tip)
        self.assertEqual(q.status(self.g)["state"]["history"][-1]["batch"]["items"][-1]["target"], b)

    def test_dot_worker_chain_and_non_event_changes_refuse_composition(self):
        a,_ = self.event(self.g,"dot",self.base,change_id="CL-1")
        b,_ = self.event(self.h,"dot",self.base,change_id="CL-2")
        ar = self.request(self.g,"dot","events",self.base,a)
        br = self.request(self.h,"dot","events",self.base,b)
        q.begin(self.g,"events"); q.append(self.g,ar["ref"])
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.append(self.g,br["ref"])

    def test_late_disjoint_event_after_canonical_publication(self):
        a,_=self.event(self.g,"claude",self.base,change_id="CL-1")
        b,pb=self.event(self.h,"chatgpt",self.base,change_id="CL-2")
        ar=self.request(self.g,"claude","events",self.base,a)
        br=self.request(self.h,"chatgpt","events",self.base,b)
        q.begin(self.g,"events");q.append(self.g,ar["ref"]);q.seal(self.g)
        q.publish(self.g,self.root/"first.log","fixture")
        v=q.collect(self.g,seal_when_ready=True)
        self.assertEqual(v["state"]["phase"],"sealed")
        final=q.publish(self.g,self.root/"second.log","fixture")
        self.assertEqual(self.g.file(final["main"],pb),self.h.file(b,pb))

    def reserve_fixture(self, g, actor, base, task, **kw):
        target, path = self.event(g, actor, base, change_id=task, task_protocol=2,
                                  base_commit=base, claim_baseline=q.sha256(g.file(base, "knowledge/BASELINE.json")), **kw)
        return target, Path(path).stem

    def seal_fixture(self, g, actor, base, task, claim, state="candidate_ready", **kw):
        authors = kw.pop("proof_authors", [actor])
        reservation = q.read_json(g.file(base, f"knowledge/events/{actor}/{claim}.json"), "fixture")
        directory = f"candidates/{task}/{claim}"
        report = b"fixture sealed attempt"
        manifest = q.encode(dict(schema=1, change_id=task, claim_id=claim,
                                 base_commit=reservation["base_commit"], baseline_sha256=reservation["claim_baseline"],
                                 proof_authors=authors, files={"REPORT.md":q.sha256(report)}))
        ident = uuid.uuid4().hex
        e = dict(id=ident, type="change", task_protocol=2, actor=actor, change_id=task, state=state,
                 previous=claim, claim_id=claim, candidate_dir=directory, resolution_revision=q.sha256(manifest),
                 proof_authors=authors, **kw)
        commit = g.commit_files(base, {directory+"/MANIFEST.json":manifest, directory+"/REPORT.md":report,
                                       f"knowledge/events/{actor}/{ident}.json":q.encode(e)}, "fixture sealed candidate")
        return commit, directory, e

    def candidate_review_fixture(self):
        base, claim = self.reserve_fixture(self.g,"chatgpt",self.base,"CL-1")
        base, directory, sealed = self.seal_fixture(self.g,"chatgpt",base,"CL-1",claim)
        base, other_claim = self.reserve_fixture(self.g,"dot",base,"CL-2")
        self.g.cas(q.MAIN,self.base,base)
        self.h.snapshot()
        advance, other_dir, other_seal = self.seal_fixture(self.g,"dot",base,"CL-2",other_claim,state="partial")
        review = dict(change_id="CL-1", state="candidate_verified", task_protocol=2, claim_id=claim,
                      previous=sealed["id"], resolution_revision=sealed["resolution_revision"], provenance_checked=True)
        return base, advance, directory, other_dir, review, other_seal

    def receipt_transport_fixture(self, authors=None, receipt_override=None):
        base, claim = self.reserve_fixture(self.g, "chatgpt", self.base, "CL-1")
        base, directory, sealed = self.seal_fixture(
            self.g, "chatgpt", base, "CL-1", claim, proof_authors=authors or ["chatgpt"])
        fields = dict(change_id="CL-1", task_protocol=2, claim_id=claim,
                      resolution_revision=sealed["resolution_revision"], provenance_checked=True)
        base, verified = self.event(self.g, "claude", base, state="candidate_verified",
                                    previous=sealed["id"], **fields)
        base, accepted = self.event(self.g, "claude", base, state="candidate_accepted",
                                    previous=Path(verified).stem, **fields)
        receipt_path = f"knowledge/integrations/{claim}.json"
        evidence_path = f"knowledge/integrations/{claim}/fixture-evidence.log"
        evidence = b"fixture host pass only"
        receipt = dict(schema=1, change_id="CL-1", candidate_sha256=fields["resolution_revision"],
                       source_commit=base, build_status="integrated_host_pass",
                       documentation="fixture only", catalogue_records=["P1"],
                       evidence={evidence_path:q.sha256(evidence)})
        receipt.update(receipt_override or {})
        raw = q.encode(receipt)
        base = self.g.commit_files(base, {receipt_path:raw,evidence_path:evidence},
                                   "fixture published receipt")
        base, other_claim = self.reserve_fixture(self.g, "dot", base, "CL-2")
        advance, other_dir, _ = self.seal_fixture(self.g, "dot", base, "CL-2",
                                              other_claim, state="partial")
        event = dict(change_id="CL-1", state="resolved_pending_review", task_protocol=2,
                     claim_id=claim, previous=Path(accepted).stem,
                     integration_receipt=receipt_path, resolution_revision=q.sha256(raw))
        return base, advance, directory, other_dir, event, Path(verified).stem

    def test_receipt_bound_integration_crosses_disjoint_candidate_in_both_orders(self):
        base, advance, directory, other_dir, event, _ = self.receipt_transport_fixture()
        target, path = self.event(self.g, "chatgpt", base, **event)
        for source, tip in ((target, advance), (advance, target)):
            with self.subTest(source=source):
                composed = self.assert_composed_bytes(base, source, tip)
                self.assertEqual(self.g.file(composed,path),self.g.file(target,path))
                self.assertEqual(self.g.file(composed,event["integration_receipt"]),
                                 self.g.file(base,event["integration_receipt"]))
                for d in (directory, other_dir):
                    self.assertEqual(self.g.text("rev-parse",f"{advance}:{d}"),
                                     self.g.text("rev-parse",f"{composed}:{d}"))

    def test_receipt_transport_refuses_invalid_event_and_unsupported_states(self):
        base, advance, _, _, event, verified = self.receipt_transport_fixture()
        for override, reason in (
                ({"resolution_revision":"0"*64},"receipt digest mismatch"),
                ({"integration_receipt":"knowledge/integrations/other.json"},"exact canonical receipt"),
                ({"previous":verified},"canonical candidate acceptance"),
                ({"previous":uuid.uuid4().hex},"referenced event missing"),
                ({"proof_authors":["dot"]},"changes sealed proof authorship"),
                ({"task_protocol":1},"not an exact protocol-2 integration event"),
                ({"state":"verified"},"only exact independent"),
                ({"state":"closed"},"only exact independent"),
                ({"state":"integration_blocked"},"only exact independent")):
            with self.subTest(override=override):
                target,_ = self.event(self.g,"chatgpt",base,**dict(event,**override))
                with self.assertRaisesRegex(q.QueueError,reason):
                    q.composition_allowed(self.g,dict(kind="events",base=base,target=target),advance)
        target,_=self.event(self.g,"chatgpt",base,**event)
        mixed,_=self.event(self.g,"chatgpt",target,change_id="CL-3",state="in_progress",
                           task_protocol=2,base_commit=base,
                           claim_baseline=q.sha256(self.g.file(base,"knowledge/BASELINE.json")))
        with self.assertRaisesRegex(q.QueueError,"integration-event-only"):
            q.composition_allowed(self.g,dict(kind="events",base=base,target=mixed),advance)

    def test_receipt_transport_refuses_bad_receipt_evidence_and_no_verifier(self):
        for override,reason in (
                ({"candidate_sha256":"0"*64},"canonical candidate acceptance"),
                ({"build_status":"existing_result_confirmed"},"not an existing native host-pass receipt"),
                ({"source_commit":"0"*40},"not an exact commit|git rev-parse failed"),
                ({"evidence":{"knowledge/BASELINE.json":"0"*64}},"evidence digest mismatch"),
                ({"evidence":{"../outside":"0"*64}},"invalid retained integration path")):
            with self.subTest(override=override):
                base, advance, _, _, event, _ = self.receipt_transport_fixture(receipt_override=override)
                target,_=self.event(self.g,"chatgpt",base,**event)
                with self.assertRaisesRegex(q.QueueError,reason):
                    q.composition_allowed(self.g,dict(kind="events",base=base,target=target),advance)
        base, advance, _, _, event, _ = self.receipt_transport_fixture(authors=["chatgpt","dot"])
        target,_=self.event(self.g,"claude",base,**event)
        with self.assertRaisesRegex(q.QueueError,"no independent verifier"):
            q.composition_allowed(self.g,dict(kind="events",base=base,target=target),advance)

    def test_receipt_transport_preserves_disjointness_and_retained_receipt(self):
        base, advance, _, _, event, _ = self.receipt_transport_fixture()
        target,path=self.event(self.g,"chatgpt",base,**event)
        overlapping,_=self.event(self.g,"dot",advance,state="open",change_id="CL-1")
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.composition_allowed(self.g,dict(kind="events",base=base,target=target),overlapping)
        e=q.read_json(self.g.file(target,path),path)
        for p in (event["integration_receipt"], f"knowledge/integrations/{event['claim_id']}/fixture-evidence.log"):
            with self.subTest(path=p):
                tampered=self.g.commit_files(advance,{p:b"tampered"},"fixture changed retained file")
                with self.assertRaisesRegex(q.QueueError,"retained integration file changed"):
                    q.check_receipt_bound_integrations(self.g,base,tampered,{e["id"]:e})
                with self.assertRaisesRegex(q.QueueError,"regular additions"):
                    q.composition_allowed(self.g,dict(kind="events",base=base,target=target),tampered)

    def test_candidate_review_crosses_staged_sealed_additions(self):
        base, advance, directory, other_dir, review, _ = self.candidate_review_fixture()
        decision, path = self.event(self.h,"claude",base,**review)
        next_review = dict(review, state="candidate_accepted", previous=Path(path).stem)
        target, p2 = self.event(self.h,"claude",decision,**next_review)
        ar = self.request(self.g,"dot","events",base,advance)
        br = self.request(self.h,"claude","events",base,target)
        q.begin(self.g,"events");q.append(self.g,ar["ref"])
        s=q.append(self.g,br["ref"])
        tip=s["batch"]["tip"]
        self.assertEqual(self.g.changes(advance,tip),self.g.changes(base,target))
        for p in (path,p2):self.assertEqual(self.g.file(tip,p),self.h.file(target,p))
        for d in (directory,other_dir):
            self.assertEqual(self.g.text("rev-parse",f"{advance}:{d}"),self.g.text("rev-parse",f"{tip}:{d}"))
        self.assertEqual(self.main(),base)
        q.seal(self.g);q.publish(self.g,self.root/"asymmetric.log","fixture transport only")
        self.assertEqual(self.main(),tip)

    def test_late_candidate_review_crosses_canonical_sealed_additions(self):
        base, advance, _, _, review, _ = self.candidate_review_fixture()
        target,path=self.event(self.h,"claude",base,**review)
        ar=self.request(self.g,"dot","events",base,advance)
        br=self.request(self.h,"claude","events",base,target)
        q.begin(self.g,"events");q.append(self.g,ar["ref"]);q.seal(self.g)
        q.publish(self.g,self.root/"candidate-first.log","fixture")
        s=q.collect(self.g,seal_when_ready=True)["state"]
        self.assertEqual(s["phase"],"sealed")
        self.assertEqual(s["batch"]["items"][0]["ref"],br["ref"])
        q.publish(self.g,self.root/"review-late.log","fixture")
        self.assertEqual(self.g.file(self.main(),path),self.h.file(target,path))

    def test_reservation_order_vs_independent_review_both_directions(self):
        base, _, _, _, review, _ = self.candidate_review_fixture()
        reserved, _ = self.reserve_fixture(self.g,"chatgpt",base,"CL-3",blocking_dependencies=[review["previous"]])
        checked, _ = self.event(self.g,"claude",base,**review)
        for source, tip in ((reserved,checked),(checked,reserved)):
            with self.subTest(source=source):
                x={"kind":"events","base":base,"target":source}
                composed=q.compose(self.g,x,tip)
                q.check_composition(self.g,dict(x,parent=tip,composed=composed))
                self.assertEqual(self.g.changes(tip,composed),self.g.changes(base,source))
        target,_=self.event(self.g,"chatgpt",base,change_id="CL-1",state="integration_blocked",previous=review["previous"])
        for source, tip in ((target,reserved),(reserved,target)):
            with self.assertRaisesRegex(q.QueueError,"overlapping order edge"):
                q.composition_allowed(self.g,{"kind":"events","base":base,"target":source},tip)
        wrong,_=self.event(self.g,"claude",base,**dict(review,resolution_revision="0"*64))
        with self.assertRaisesRegex(q.QueueError,"digest mismatch"):
            q.composition_allowed(self.g,{"kind":"events","base":base,"target":wrong},reserved)
        other,_=self.reserve_fixture(self.g,"claude",base,"CL-4",blocking_dependencies=[review["previous"]])
        with self.assertRaisesRegex(q.QueueError,"overlapping order edge"):
            q.composition_allowed(self.g,{"kind":"events","base":base,"target":checked},other)
        foreign,_=self.event(self.g,"claude",base,**dict(review,blocking_dependencies=[review["previous"]]))
        with self.assertRaisesRegex(q.QueueError,"overlapping decision references"):
            q.composition_allowed(self.g,{"kind":"events","base":base,"target":foreign},reserved)
        same,_=self.reserve_fixture(self.g,"chatgpt",base,"CL-1",blocking_dependencies=[review["previous"]])
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.composition_allowed(self.g,{"kind":"events","base":base,"target":checked},same)

    def test_reservation_source_base_survives_composition(self):
        for actor in sorted(q.ACTORS):
            with self.subTest(actor=actor):
                base,claim=self.reserve_fixture(self.g,actor,self.base,"CL-1")
                released,p=self.event(self.g,actor,base,change_id="CL-1",state="blocked",previous=claim,claim_id=claim)
                dependency={"worker_previous":Path(p).stem} if actor=="dot" else {"blocking_dependencies":[Path(p).stem]}
                # Authentic CLI base after committing release, but that author-side commit would disappear from main.
                unsafe,_=self.reserve_fixture(self.g,actor,released,"CL-2",**dependency)
                sibling,_=self.event(self.g,"claude" if actor=="dot" else "dot",base,change_id="CL-9",state="verified")
                x={"kind":"events","base":base,"target":unsafe}
                self.assertEqual(q.compose(self.g,x,base),unsafe)
                with self.assertRaisesRegex(q.QueueError,"reservation base_commit would leave canonical ancestry"):
                    q.compose(self.g,x,sibling)
                # Generate both events against the same HEAD before committing either one.
                ident=uuid.uuid4().hex; path=f"knowledge/events/{actor}/{ident}.json"
                e=dict(id=ident,actor=actor,type="change",change_id="CL-2",state="in_progress",task_protocol=2,
                       base_commit=base,claim_baseline="a"*64,**dependency)
                safe=self.g.commit_files(base,{p:self.g.file(released,p),path:q.encode(e)},"same-HEAD handoff")
                req={"kind":"events","base":base,"target":safe}
                composed=q.compose(self.g,req,sibling)
                q.check_composition(self.g,dict(req,parent=sibling,composed=composed))
                self.assertTrue(self.g.ancestor(e["base_commit"],composed))
                self.assertEqual(self.g.file(composed,path),self.g.file(safe,path))
                # Never relax a cross-request dependency, including a reservation order edge.
                cross,_=self.reserve_fixture(self.g,"claude" if actor=="dot" else actor,base,"CL-3",blocking_dependencies=[Path(p).stem])
                with self.assertRaisesRegex(q.QueueError,"cross-request decision dependency"):
                    q.composition_allowed(self.g,{"kind":"events","base":base,"target":cross},released)

    def test_candidate_extension_refuses_wrong_review_binding(self):
        base, advance, _, _, review, other = self.candidate_review_fixture()
        cases=[("claude",dict(review,resolution_revision="0"*64),"digest mismatch"),
               ("claude",dict(review,previous=uuid.uuid4().hex),"missing or ambiguous"),
               ("claude",dict(review,previous=review["claim_id"]),"predecessor does not bind"),
               ("claude",dict(review,provenance_checked=False),"only exact independent"),
               ("claude",dict(review,state="candidate_accepted"),"predecessor does not bind"),
               ("chatgpt",review,"independent candidate authorship"),
               ("claude",dict(review,change_id="CL-2",claim_id=other["claim_id"],previous=other["id"],
                              resolution_revision=other["resolution_revision"]),"missing sealed manifest"),
               ("claude",dict(review,state="in_progress"),"only fresh reservations"),
               ("claude",dict(review,state="verified"),"only exact independent"),
               ("claude",dict(review,type="review",target_kind="record",target_id="P1"),"only exact independent")]
        for actor, fields, reason in cases:
            with self.subTest(actor=actor,fields=fields):
                target,_=self.event(self.g,actor,base,**fields)
                with self.assertRaisesRegex(q.QueueError,reason):
                    q.composition_allowed(self.g,{"kind":"events","base":base,"target":target},advance)

    def test_candidate_extension_refuses_shared_task_reference_and_worker_chain(self):
        base, advance, _, _, review, other = self.candidate_review_fixture()
        target,_=self.event(self.g,"claude",base,**dict(review,blocking_dependencies=[other["claim_id"]]))
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.composition_allowed(self.g,{"kind":"events","base":base,"target":target},advance)
        target,_=self.event(self.g,"dot",base,**review)
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.composition_allowed(self.g,{"kind":"events","base":base,"target":target},advance)
        advance,_=self.event(self.g,"chatgpt",advance,change_id="CL-1",state="open")
        target,_=self.event(self.g,"claude",base,**review)
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.composition_allowed(self.g,{"kind":"events","base":base,"target":target},advance)

    def test_candidate_extension_refuses_non_additive_or_unsealed_intervening_range(self):
        base, advance, directory, other_dir, review, _ = self.candidate_review_fixture()
        target,_=self.event(self.g,"claude",base,**review)
        x={"kind":"events","base":base,"target":target}
        cases=[(self.g.commit_files(advance,{directory+"/extra.log":b"x"},"append to old candidate"),"pre-existed"),
               (self.g.commit_files(advance,{other_dir+"/extra.log":b"x"},"append to sealed candidate"),"already sealed"),
               (self.g.commit_files(advance,{other_dir+"/REPORT.md":b"changed"},"modify candidate"),"regular additions"),
               (self.g.commit_files(advance,{"knowledge/config_migrations/1234.json":b"{}"},"source/data edit"),"unsupported path"),
               (self.g.commit_files(advance,{"knowledge/publication_queue.py":b"changed"},"policy edit"),"regular additions")]
        claim,_=self.reserve_fixture(self.g,"chatgpt",advance,"CL-3")
        # Use the actual reservation from the intermediate commit, but omit a manifest and seal.
        reservation_path=self.g.changes(advance,claim)[0][0]
        pending=f"candidates/CL-3/{Path(reservation_path).stem}/draft.lean"
        cases.append((self.g.commit_files(claim,{pending:b"draft"},"unsealed draft"),"sealed once"))
        for tip, reason in cases:
            with self.subTest(reason=reason):
                with self.assertRaisesRegex(q.QueueError,reason):q.composition_allowed(self.g,x,tip)
        bad_event=f"knowledge/events/claude/{uuid.uuid4().hex}.json"
        malformed=self.g.commit_files(base,{bad_event:b"[]"},"malformed event object")
        with self.assertRaisesRegex(q.QueueError,"malformed event object"):
            q.composition_allowed(self.g,dict(x,target=malformed),advance)
        with self.assertRaisesRegex(q.QueueError,"manifest does not bind"):
            malformed_path=f"{other_dir}/MANIFEST.json"
            q.sealed_manifest(self.g,self.g.commit_files(advance,{malformed_path:b"[]"},"malformed manifest"),
                              other_dir,"CL-2",other_dir.split("/")[-1],q.sha256(b"[]"))
        # A transient non-event change that disappears in the net diff must still be rejected.
        shadow=self.g.commit_files(advance,{"shadow.py":b"x"},"temporary file")
        with tempfile.TemporaryDirectory() as td:
            env=dict(self.g.env,GIT_INDEX_FILE=str(Path(td)/"index"))
            self.g.run("read-tree",shadow,env=env)
            self.g.run("update-index","--force-remove","shadow.py",env=env)
            tree=self.g.text("write-tree",env=env)
            tip=self.g.text("commit-tree",tree,"-p",shadow,data=b"remove temporary file\n")
        self.assertEqual(self.g.tree(tip),self.g.tree(advance))
        with self.assertRaisesRegex(q.QueueError,"unsupported path"):
            q.composition_allowed(self.g,x,tip)

    def simultaneous_candidates(self):
        base, ca = self.reserve_fixture(self.g, "chatgpt", self.base, "CL-1")
        base, cb = self.reserve_fixture(self.g, "dot", base, "CL-2")
        self.g.cas(q.MAIN, self.base, base)
        self.h.snapshot()
        a, da, ea = self.seal_fixture(self.g, "chatgpt", base, "CL-1", ca)
        b, db, eb = self.seal_fixture(self.h, "dot", base, "CL-2", cb, state="partial")
        return base, a, b, da, db, ea, eb

    def assert_composed_bytes(self, base, source, tip):
        req = dict(kind="events", base=base, target=source)
        composed = q.compose(self.g, req, tip)
        q.check_composition(self.g, dict(req, parent=tip, composed=composed))
        self.assertEqual(self.g.changes(base, source), self.g.changes(tip, composed))
        for p, _, _, _ in self.g.changes(base, source):
            self.assertEqual(self.g.file(source, p), self.g.file(composed, p))
        return composed

    def test_disjoint_sealed_candidates_compose_both_orders(self):
        base, a, b, da, db, _, _ = self.simultaneous_candidates()
        self.g.run("fetch", str(self.other), b)
        for source, tip in ((a, b), (b, a)):
            with self.subTest(source=source):
                composed = self.assert_composed_bytes(base, source, tip)
                for c,d in ((a,da),(b,db)):
                    self.assertEqual(self.g.text("rev-parse", f"{c}:{d}"),
                                     self.g.text("rev-parse", f"{composed}:{d}"))

    def test_disjoint_candidate_tickets_publish_one_train_and_keep_originals(self):
        base, a, b, da, db, _, _ = self.simultaneous_candidates()
        ar = self.request(self.g, "chatgpt", "events", base, a)
        br = self.request(self.h, "dot", "events", base, b)
        q.begin(self.g, "events"); q.append(self.g, ar["ref"]); s = q.append(self.g, br["ref"])
        tip = s["batch"]["tip"]
        self.assertEqual(self.main(), base)
        q.seal(self.g)
        result = q.publish(self.h, self.root/"candidate-pair.log", "fixture transport only")
        self.assertEqual(result["main"], tip)
        self.assertEqual(self.g.file(tip, da+"/MANIFEST.json"), self.g.file(a, da+"/MANIFEST.json"))
        self.assertEqual(self.g.file(tip, db+"/MANIFEST.json"), self.h.file(b, db+"/MANIFEST.json"))
        history = q.status(self.g)["state"]["history"][-1]
        self.assertEqual([x["target"] for x in history["batch"]["items"]], [a,b])
        self.assertTrue(self.g.ancestor(br["envelope"], self.ctl()))

    def test_three_independent_sealed_candidates_share_one_train(self):
        base, ca = self.reserve_fixture(self.g,"chatgpt",self.base,"CL-1")
        base, cb = self.reserve_fixture(self.g,"dot",base,"CL-2")
        base, cc = self.reserve_fixture(self.g,"claude",base,"CL-3")
        self.g.cas(q.MAIN,self.base,base); self.h.snapshot()
        a, da, _ = self.seal_fixture(self.g,"chatgpt",base,"CL-1",ca)
        b, db, _ = self.seal_fixture(self.h,"dot",base,"CL-2",cb,state="partial")
        c, dc, _ = self.seal_fixture(self.g,"claude",base,"CL-3",cc)
        entries=[self.request(self.g,"chatgpt","events",base,a),
                 self.request(self.h,"dot","events",base,b),
                 self.request(self.g,"claude","events",base,c)]
        q.begin(self.g,"events")
        for r in entries:
            state=q.append(self.g,r["ref"])
        tip=state["batch"]["tip"]
        self.assertEqual(len(state["batch"]["items"]),3)
        for t,d in ((a,da),(b,db),(c,dc)):
            self.assertEqual(self.g.text("rev-parse",f"{tip}:{d}"),self.g.text("rev-parse",f"{t}:{d}"))
        q.seal(self.g);q.publish(self.g,self.root/"three-candidates.log","fixture transport only")
        self.assertEqual(self.main(),tip)

    def test_composition_recheck_detects_changed_candidate_bytes(self):
        base,a,b,da,_,_,_=self.simultaneous_candidates()
        self.g.run("fetch",str(self.other),b)
        x=dict(kind="events",base=base,target=a)
        composed=q.compose(self.g,x,b)
        files={p:self.g.file(composed,p) for p,_,_,_ in self.g.changes(b,composed)}
        files[da+"/REPORT.md"]=b"modified proof report"
        forged=self.g.commit_files(b,files,"tampered composition")
        with self.assertRaisesRegex(q.QueueError,"bytes or paths changed"):
            q.check_composition(self.g,dict(x,parent=b,composed=forged))
        self.assertTrue(q.paths_overlap({"candidates/a/d/f"},{"candidates/a/d/f/g"}))
        self.assertFalse(q.paths_overlap({"candidates/a/d/f"},{"candidates/a/d/file"}))

    def test_late_candidate_composes_over_canonical_candidate_and_reservation(self):
        base, a, b, da, db, _, eb = self.simultaneous_candidates()
        ar = self.request(self.g, "chatgpt", "events", base, a)
        br = self.request(self.h, "dot", "events", base, b)
        q.begin(self.g, "events"); q.append(self.g, br["ref"]); q.seal(self.g)
        q.publish(self.g, self.root/"candidate-first.log", "fixture")
        advanced, _ = self.reserve_fixture(self.g, "dot", b, "CL-3", worker_previous=eb["id"])
        er = self.request(self.g, "dot", "events", b, advanced)
        q.begin(self.g, "events"); q.append(self.g, er["ref"]); q.seal(self.g)
        q.publish(self.g, self.root/"reservation-next.log", "fixture")
        state = q.collect(self.g, seal_when_ready=True)["state"]
        self.assertEqual(state["batch"]["items"][0]["ref"], ar["ref"])
        q.publish(self.g, self.root/"late-candidate.log", "fixture")
        self.assertEqual(self.g.file(self.main(), da+"/MANIFEST.json"), self.g.file(a, da+"/MANIFEST.json"))

    def test_candidate_and_independent_reservation_or_review_both_orders(self):
        base, advance, _, _, review, _ = self.candidate_review_fixture()
        reservation, _ = self.reserve_fixture(self.g, "claude", base, "CL-3")
        decision, _ = self.event(self.g, "claude", base, **review)
        for other in (reservation, decision):
            for source, tip in ((advance, other),(other, advance)):
                with self.subTest(source=source, tip=tip):
                    self.assert_composed_bytes(base, source, tip)

    def test_stale_candidate_atomic_handoff_requires_original_published_source(self):
        base, a, b, da, _, ea, _ = self.simultaneous_candidates()
        self.g.run("fetch", str(self.other), b)
        unsafe, _ = self.reserve_fixture(self.g, "chatgpt", a, "CL-3", blocking_dependencies=[ea["id"]])
        with self.assertRaisesRegex(q.QueueError, "reservation base_commit would leave canonical ancestry"):
            q.compose(self.g, dict(kind="events",base=base,target=unsafe), b)
        self.assertEqual(q.compose(self.g,dict(kind="events",base=base,target=unsafe),base),unsafe)
        files = {p:self.g.file(a,p) for p,_,_,_ in self.g.changes(base,a)}
        ident = uuid.uuid4().hex
        follow = uuid.uuid4().hex
        files[f"knowledge/events/chatgpt/{follow}.json"] = q.encode(dict(
            id=follow,actor="chatgpt",type="followup_change",state="open",task_protocol=2,
            change_id="CL-1",claim_id=ea["claim_id"],previous=ea["claim_id"],blocking=False))
        # One clean published HEAD, then CLI-like release/order edges and a new claim.
        path=f"knowledge/events/chatgpt/{ident}.json"
        files[path] = q.encode(dict(id=ident,actor="chatgpt",type="change",state="in_progress",
                                   task_protocol=2,change_id="CL-3",base_commit=base,
                                   claim_baseline=q.sha256(self.g.file(base,"knowledge/BASELINE.json")),
                                   blocking_dependencies=[ea["id"]]))
        safe = self.g.commit_files(base,files,"same published HEAD handoff")
        composed = self.assert_composed_bytes(base,safe,b)
        self.assertTrue(self.g.ancestor(base,composed))
        self.assertEqual(self.g.file(composed,path),files[path])
        self.assertEqual(self.g.file(composed,da+"/MANIFEST.json"),self.g.file(a,da+"/MANIFEST.json"))

    def test_candidate_transport_refuses_same_actor_and_shared_task(self):
        base, a, b, _, _, ea, _ = self.simultaneous_candidates()
        self.g.run("fetch", str(self.other), b)
        same, _ = self.reserve_fixture(self.g, "chatgpt", base, "CL-3")
        for source, tip in ((a,same),(same,a)):
            with self.assertRaisesRegex(q.QueueError,"overlapping"):
                q.compose(self.g,dict(kind="events",base=base,target=source),tip)
        same_task, _ = self.reserve_fixture(self.g, "claude",base,"CL-1")
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.compose(self.g,dict(kind="events",base=base,target=a),same_task)
        # New candidate bytes cannot depend on a sibling's newly emitted event.
        sibling_event, p = self.event(self.g,"claude",base,change_id="CL-9",state="verified")
        cross, _ = self.reserve_fixture(self.g,"chatgpt",base,"CL-4",blocking_dependencies=[Path(p).stem])
        with self.assertRaisesRegex(q.QueueError,"cross-request decision dependency"):
            q.compose(self.g,dict(kind="events",base=base,target=cross),sibling_event)

    def test_candidate_transport_rejects_bad_seals_and_unpublished_claims(self):
        base, a, b, da, _, ea, _ = self.simultaneous_candidates()
        self.g.run("fetch", str(self.other), b)
        files = {p:self.g.file(a,p) for p,_,_,_ in self.g.changes(base,a)}
        mp=da+"/MANIFEST.json"
        ep=f"knowledge/events/chatgpt/{ea['id']}.json"
        for key,value,reason in (
            ("files",{"REPORT.md":"0"*64},"manifest file digests"),
            ("base_commit",base,"source binding"),
            ("proof_authors",["claude"],"authorship")):
            with self.subTest(key=key):
                m=q.read_json(files[mp],"fixture"); m[key]=value
                altered=dict(files); altered[mp]=q.encode(m)
                altered[ep]=q.encode(dict(ea,resolution_revision=q.sha256(altered[mp])))
                target=self.g.commit_files(base,altered,"bad sealed fixture")
                with self.assertRaisesRegex(q.QueueError,reason):
                    q.compose(self.g,dict(kind="events",base=base,target=target),b)
        unsealed=self.g.commit_files(base,{da+"/REPORT.md":files[da+"/REPORT.md"]},"unsealed draft")
        with self.assertRaisesRegex(q.QueueError,"sealed once"):
            q.compose(self.g,dict(kind="events",base=base,target=unsealed),b)
        claim, cid = self.reserve_fixture(self.g,"claude",base,"CL-4")
        candidate, _, _ = self.seal_fixture(self.g,"claude",claim,"CL-4",cid)
        with self.assertRaisesRegex(q.QueueError,"referenced event missing|already exist unchanged"):
            q.compose(self.g,dict(kind="events",base=base,target=candidate),b)

    def test_composed_candidate_gate_failure_does_not_publish(self):
        self.baseline_update({"knowledge/validate_event_publication.py":fixture_gate("events",bad=True)})
        base,a,b,_,_,_,_=self.simultaneous_candidates()
        ar=self.request(self.g,"chatgpt","events",base,a); br=self.request(self.h,"dot","events",base,b)
        q.begin(self.g,"events"); q.append(self.g,ar["ref"]); q.append(self.g,br["ref"]);q.seal(self.g)
        sealed=self.ctl()
        with self.assertRaisesRegex(q.QueueError,"gate failed"):
            q.publish(self.g,self.root/"refusal.log","fixture")
        self.assertEqual(self.main(),base)
        self.assertEqual(self.ctl(),sealed)

    def test_atomic_claim_handoff_in_one_request(self):
        for actor in sorted(q.ACTORS):
            with self.subTest(actor=actor):
                start=self.main()
                task=f"CL-{70+sorted(q.ACTORS).index(actor)}"
                next_task=f"CL-{80+sorted(q.ACTORS).index(actor)}"
                base,claim=self.reserve_fixture(self.g,actor,start,task)
                self.g.cas(q.MAIN,start,base)
                submitted,_,seal=self.seal_fixture(self.g,actor,base,task,claim)
                dep={"worker_previous":seal["id"]} if actor=="dot" else {"blocking_dependencies":[seal["id"]]}
                handoff,next_claim=self.reserve_fixture(self.g,actor,submitted,next_task,**dep)
                req=self.request(self.g,actor,"events",base,handoff)
                q.begin(self.g,"events");q.append(self.g,req["ref"])
                # No use of the next claim is allowed while it is merely staged.
                premature=self.g.commit_files(handoff,{f"candidates/{next_task}/{next_claim}/draft.lean":b"x"},"premature draft")
                blocked=self.request(self.g,actor,"events",handoff,premature)
                with self.assertRaisesRegex(q.QueueError,"already published on canonical main"):
                    q.append(self.g,blocked["ref"])
                self.assertEqual(self.main(),base)
                q.seal(self.g);q.publish(self.g,self.root/f"handoff-{actor}.log","fixture transport only")
                self.assertEqual(self.main(),handoff)

    def test_replacement_durable_after_publication_or_abort(self):
        old=self.request(self.g,"dot","full_intent",self.base,self.base)
        new=self.request(self.g,"dot","full_intent",self.base,self.base,supersedes=old["request"]["ticket"])
        with self.assertRaisesRegex(q.QueueError,"unconsumed replacement"):
            q.begin(self.g,"full",old["ref"])
        s=q.begin(self.g,"full",new["ref"])
        target=self.g.commit_files(self.base,{"Research/source.txt":b"x"},"fixture")
        ready=self.request(self.g,"dot","full",self.base,target,slot=s["batch"]["id"])
        q.append(self.g,ready["ref"]);q.seal(self.g)
        q.publish(self.g,self.root/"replacement.log","fixture")
        self.assertFalse(any(z["ref"]==old["ref"] for z in q.status(self.h)["pending"]))
        self.assertEqual(q.collect(self.g)["state"]["phase"],"idle")
        with self.assertRaisesRegex(q.QueueError,"consumed"):
            q.begin(self.g,"full",old["ref"])
        old2=self.request(self.g,"claude","full_intent",target,target)
        new2=self.request(self.g,"claude","full_intent",target,target,supersedes=old2["request"]["ticket"])
        q.begin(self.g,"full",new2["ref"]);q.abort(self.g,"cancel successor")
        self.assertFalse(any(z["ref"]==old2["ref"] for z in q.status(self.h)["pending"]))

    def test_exact_target_external_before_push_and_race(self):
        target,_=self.prep_events()
        old=self.ctl()
        new=self.g.commit_files(old,{"fixture.txt":b"x"},"receipt")
        # Between final precheck and receive-pack the exact target can appear.
        self.h.snapshot()
        original=self.g.run
        def race(*args, **kw):
            if args[:2]==("push","--porcelain"):
                self.h.cas(q.MAIN,self.base,target)
            return original(*args,**kw)
        with mock.patch.object(self.g,"run",side_effect=race):
            res=self.g.atomic_publish(old,new,self.base,target)
        self.assertTrue(res["main_noop"])
        self.assertEqual(res["guarantee"],"exact_postconditions_only")
        self.assertEqual(self.ctl(),new)
        next_ctl=self.g.commit_files(new,{"other.txt":b"x"},"fixture")
        with self.assertRaisesRegex(q.QueueError,"already moved"):
            self.g.atomic_publish(new,next_ctl,self.base,target)
        self.assertEqual(self.ctl(),new)

    def test_workflow_changes_cannot_self_validate(self):
        for path in ("knowledge/validate_publication.py","knowledge/review.py",
                     "knowledge/__init__.py","knowledge/publication_queue_policy.json",
                     "tools/export/prepare_scoped.py",".github/workflows/catalogue.yml",
                     "build.py","AGENTS.md","knowledge/task_provenance.json"):
            with self.subTest(path=path):
                target=self.g.commit_files(self.base,{path:b"malicious fixture"},"fixture")
                with self.assertRaisesRegex(q.QueueError,"MAINTENANCE_REQUIRED"):
                    self.request(self.g,"dot","full",self.base,target)
        self.assertEqual(self.main(),self.base)

    def test_manifest_protects_sealed_candidate_at_admission(self):
        a,p=self.event(self.g,"chatgpt",self.base)
        ident=Path(p).stem
        path=f"candidates/CL-999/{ident}/MANIFEST.json"
        sealed=self.g.commit_files(a,{path:b"{}"},"sealed fixture")
        self.g.cas(q.MAIN,self.base,sealed);self.base=sealed
        target=self.g.commit_files(sealed,{path:b"changed"},"bad fixture")
        with self.assertRaisesRegex(q.QueueError,"sealed candidate"):
            self.request(self.g,"chatgpt","events",sealed,target)

    def test_intent_does_not_freeze_automatic_collection(self):
        intent=self.request(self.g,"dot","full_intent",self.base,self.base)
        a,_=self.event(self.g,"claude",self.base)
        self.request(self.g,"claude","events",self.base,a)
        view=q.collect(self.g,seal_when_ready=True)
        self.assertEqual(view["state"]["batch"]["mode"],"events")
        q.publish(self.g,self.root/"event-before-integration.log","fixture")
        self.assertEqual(self.main(),a)

    def test_pause_fences_and_resume_requires_exact_main(self):
        target,_=self.prep_events()
        old=self.ctl()
        receipt=self.g.commit_files(old,{"fixture.txt":b"x"},"receipt")
        q.pause(self.g,"owner reviewed maintenance")
        self.assertEqual(q.collect(self.h)["state"]["phase"],"paused")
        with self.assertRaisesRegex(q.QueueError,"atomic publication not confirmed"):
            self.g.atomic_publish(old,receipt,self.base,target)
        with self.assertRaisesRegex(q.QueueError,"does not match"):
            q.resume(self.g,target,"fixture")
        q.resume(self.g,self.base,"fixture")
        self.assertEqual(q.status(self.h)["state"]["phase"],"idle")

    def test_unaccepted_receipt_stops_before_gate(self):
        # Fixture base replay produces an empty accepted-claim projection.
        script=b"""import sqlite3,sys
if sys.argv[1]=='rebuild':
 c=sqlite3.connect('knowledge/RESEARCH.sqlite')
 c.execute('CREATE TABLE _review_changes (id,status,claim_id,candidate_digest,latest,proof_authors,candidate_verifier,candidate_acceptor)')
 c.commit()
"""
        self.baseline_update({"knowledge/review.py":script})
        claim=uuid.uuid4().hex
        target=self.g.commit_files(self.base,{f"knowledge/integrations/{claim}.json":q.encode({"change_id":"CL-1","candidate_sha256":"a"*64})},"fixture")
        r=self.request(self.g,"dot","full",self.base,target)
        q.begin(self.g,"full",r["ref"]);q.seal(self.g)
        with self.assertRaisesRegex(q.QueueError,"no current exact canonical acceptance"):
            q.publish(self.g,self.root/"no.log","fixture")
        self.assertFalse((self.root/"no.log").exists())
        self.assertEqual(self.main(),self.base)

    def test_accepted_receipt_structurally_bound_to_canonical_event(self):
        claim, eid=uuid.uuid4().hex, uuid.uuid4().hex
        digest="a"*64
        event={"id":eid,"actor":"claude","state":"candidate_accepted",
               "change_id":"CL-1","resolution_revision":digest}
        row=("CL-1","candidate_accepted",claim,digest,eid,"chatgpt,dot","claude","claude")
        script=("import sqlite3,sys\nif sys.argv[1]=='rebuild':\n"
                " c=sqlite3.connect('knowledge/RESEARCH.sqlite')\n"
                " c.execute('CREATE TABLE _review_changes (id,status,claim_id,candidate_digest,latest,proof_authors,candidate_verifier,candidate_acceptor)')\n"
                f" c.execute('INSERT INTO _review_changes VALUES (?,?,?,?,?,?,?,?)',{row!r})\n"
                " c.commit()\n").encode()
        ep=f"knowledge/events/claude/{eid}.json"
        self.baseline_update({"knowledge/review.py":script,ep:q.encode(event)})
        path=f"knowledge/integrations/{claim}.json"
        target=self.g.commit_files(self.base,{path:q.encode({"change_id":"CL-1","candidate_sha256":digest})},"fixture")
        r=self.request(self.g,"dot","full",self.base,target)
        q.begin(self.g,"full",r["ref"]);q.seal(self.g)
        q.publish(self.g,self.root/"accepted.log","fixture")
        binding=q.status(self.h)["state"]["history"][-1]["acceptance_bindings"][0]
        self.assertEqual(binding["acceptance"],ep)
        self.assertEqual(binding["acceptance_sha256"],q.sha256(q.encode(event)))
        self.assertEqual(binding["candidate_sha256"],digest)

    def published_registration_fixture(self, variant=None, publish=True):
        from config_migrations import FILES
        lake = b'name = "T"\n[[lean_lib]]\nname = "T"\nsrcDir = "Foundation"\nglobs = ["A"]\n'
        export = b'import A\n\ndef exportProjectModules : Array Name := #[\n  `A\n]\n'
        self.baseline_update({"lakefile.toml": lake, "tools/export/ExportDeps_All.lean": export,
                              "Foundation/A.lean": b"old source"})
        base, claim = self.reserve_fixture(self.g, "chatgpt", self.base, "CL-1")
        base, _, seal = self.seal_fixture(self.g, "chatgpt", base, "CL-1", claim)
        fields = dict(change_id="CL-1", task_protocol=2, claim_id=claim,
                      resolution_revision=seal["resolution_revision"], provenance_checked=True)
        base, verified = self.event(self.g, "claude", base, state="candidate_verified",
                                    previous=seal["id"], **fields)
        base, accepted = self.event(self.g, "claude", base, state="candidate_accepted",
                                    previous=Path(verified).stem, **fields)
        base, other_claim = self.reserve_fixture(self.g, "dot", base, "CL-2")
        row = ("CL-1", "candidate_accepted", claim, seal["resolution_revision"],
               Path(accepted).stem, "chatgpt", "claude", "claude")
        script = ("import sqlite3,sys\nif sys.argv[1]=='rebuild':\n"
                  " c=sqlite3.connect('knowledge/RESEARCH.sqlite')\n"
                  " c.execute('CREATE TABLE _review_changes (id,status,claim_id,candidate_digest,latest,proof_authors,candidate_verifier,candidate_acceptor)')\n"
                  f" c.execute('INSERT INTO _review_changes VALUES (?,?,?,?,?,?,?,?)',{row!r})\n"
                  " c.commit()\n").encode()
        base = self.g.commit_files(base, {"knowledge/review.py": script}, "fixture replay")
        self.g.cas(q.MAIN, self.base, base)
        self.base = base
        self.h.snapshot()
        incoming, _, _ = self.seal_fixture(self.h, "dot", base, "CL-2", other_claim, state="partial")
        stale = self.request(self.h, "dot", "events", base, incoming)

        srcpath = "Foundation/B.lean"
        files = {"lakefile.toml": lake.replace(b'["A"]', b'["A", "B"]'),
                 "tools/export/ExportDeps_All.lean": export.replace(b'import A\n', b'import A\nimport B\n').replace(b'`A\n]', b'`A,\n  `B\n]'),
                 srcpath: b"new source"}
        if variant == "old_source":
            files["Foundation/A.lean"] = b"changed old source"
        source = self.g.commit_files(base, files, "fixture registered source")
        mig = "knowledge/config_migrations/0001"
        evidence = {mig+"/"+n: b"fixture migration evidence" for n in FILES}
        migration = dict(schema=1, sequence=1, actor="chatgpt", before_commit=base,
                         source_commit=source, host_commit=source, modules={"B": srcpath},
                         baseline_sha256=q.sha256(self.g.file(base, "knowledge/BASELINE.json")),
                         old_hashes={p:q.sha256(self.g.file(base,p)) for p in ("lakefile.toml","tools/export/ExportDeps_All.lean")},
                         new_hashes={p:q.sha256(files[p]) for p in ("lakefile.toml","tools/export/ExportDeps_All.lean")},
                         evidence={n:q.sha256(evidence[mig+"/"+n]) for n in FILES})
        if variant == "bad_migration_hash":
            migration["evidence"]["RUN.json"] = "0"*64
        rp = f"knowledge/integrations/{claim}"
        evidence[rp+"/proof.log"] = b"fixture proof log"
        receipt = dict(schema=1, change_id="CL-1", candidate_sha256=seal["resolution_revision"],
                       source_commit=source, build_status="integrated_host_pass",
                       evidence={srcpath:q.sha256(files[srcpath]), rp+"/proof.log":q.sha256(evidence[rp+"/proof.log"])})
        if variant == "bad_receipt_evidence":
            receipt["evidence"][rp+"/proof.log"] = "0"*64
        cid = uuid.uuid4().hex
        cp = f"knowledge/catalogue_events/chatgpt/{cid}.json"
        tables = {n: dict(columns=["module","path","source_sha256"],
                          insert=[["B",srcpath,q.sha256(files[srcpath])]], delete=[])
                  for n in ("anchors","module_queue")}
        if variant == "catalogue_delete":
            tables["anchors"]["delete"] = [["obsolete"]]
        delta = dict(schema=1, actor="chatgpt", id=cid, tables=tables)
        evidence.update({mig+".json":q.encode(migration), rp+".json":q.encode(receipt), cp:q.encode(delta)})
        if variant == "unknown_addition":
            evidence["knowledge/reports/other.md"] = b"not receipt bound"
        if variant == "full_event":
            event, ep = self.event(self.g, "chatgpt", source, change_id="CL-99")
            evidence[ep] = self.g.file(event, ep)
        full = self.g.commit_files(source, evidence, "fixture full integration")
        req = self.request(self.g, "chatgpt", "full", base, full)
        q.begin(self.g, "full", req["ref"])
        q.seal(self.g)
        if publish:
            q.publish(self.g, self.root/"registration.log", "fixture only")
        return stale, full, claim, Path(accepted).stem

    def test_published_registration_compose_canonical_and_staged_suffix(self):
        stale, full, _, _ = self.published_registration_fixture()
        refs = self.g.snapshot()
        req = stale["request"]
        with self.assertRaises(q.QueueError):
            q.composition_allowed(self.g, req, full)  # no canonical context
        self.assertEqual(next(p for p in q.status(self.g)["pending"] if p["ref"] == stale["ref"])["status"], "eligible")
        # A disjoint reduced reservation can already be staged on the new main.
        suffix, _ = self.reserve_fixture(self.g, "claude", full, "CL-3")
        later = self.request(self.g, "claude", "events", full, suffix)
        q.begin(self.g, "events")
        q.append(self.g, later["ref"])
        q.append(self.g, stale["ref"])
        s = q.seal(self.g)
        tip = s["batch"]["tip"]
        self.assertEqual(self.g.changes(req["base"], req["target"]), self.g.changes(suffix, tip))
        for p, _, _, _ in self.g.changes(req["base"], req["target"]):
            self.assertEqual(self.g.file(req["target"],p), self.g.file(tip,p))
        q.publish(self.g,self.root/"registration-events.log","fixture only")
        self.assertEqual(self.main(),tip)

    def test_registration_not_composable_before_publication(self):
        stale, target, _, _ = self.published_registration_fixture(publish=False)
        with self.assertRaises(q.QueueError):
            q.composition_allowed(self.g, stale["request"], target, self.g.snapshot())
        self.assertEqual(self.main(),self.base)

    def test_registration_refuses_same_task_shared_reference_and_record_review(self):
        stale, target, claim, accepted = self.published_registration_fixture()
        refs = self.g.snapshot()
        for fields in (dict(change_id="CL-1"), dict(change_id="CL-5", blocking_dependencies=[accepted]),
                       dict(type="review",state="verified",target_id="P1",target_kind="paper")):
            actor = "dot"
            fields = dict(fields)
            fields.setdefault("task_protocol",2)
            fields.update(base_commit=self.base,claim_baseline=q.sha256(self.g.file(self.base,"knowledge/BASELINE.json")))
            incoming,_ = self.event(self.g,actor,self.base,**fields)
            with self.subTest(fields=fields),self.assertRaises(q.QueueError):
                q.composition_allowed(self.g,dict(kind="events",base=self.base,target=incoming),target,refs)

    def test_registration_refuses_log_tampering(self):
        stale, target, _, _ = self.published_registration_fixture()
        refs = self.g.snapshot()
        s = q.state_at(self.g,refs)
        gate_path = "gates/"+s["history"][-1]["batch"]["id"]+".log"
        falsified = self.g.commit_files(refs[q.CONTROL],{gate_path:b"tampered"},"fixture damaged log")
        with self.assertRaisesRegex(q.QueueError,"gate evidence mismatch"):
            q.composition_allowed(self.g,stale["request"],target,{**refs,q.CONTROL:falsified})

    def test_published_registration_refuses_existing_source_edit(self):
        self.assert_registration_variant_refused("old_source")

    def test_published_registration_refuses_unknown_addition(self):
        self.assert_registration_variant_refused("unknown_addition")

    def test_published_registration_refuses_catalogue_delete(self):
        self.assert_registration_variant_refused("catalogue_delete")

    def test_published_registration_refuses_bad_migration_hash(self):
        self.assert_registration_variant_refused("bad_migration_hash")

    def test_published_registration_refuses_bad_receipt_evidence(self):
        self.assert_registration_variant_refused("bad_receipt_evidence")

    def test_published_registration_refuses_full_events(self):
        self.assert_registration_variant_refused("full_event")

    def assert_registration_variant_refused(self, variant):
        stale, target, _, _ = self.published_registration_fixture(variant=variant)
        with self.assertRaises(q.QueueError):
            q.composition_allowed(self.g,stale["request"],target,self.g.snapshot())
        self.assertEqual(self.main(),target)  # the fixture gate was passed, but composition refused

    def test_only_additive_lakefile_and_export_imports(self):
        lake=b'name="fixture"\ndefaultTargets=["A"]\n[[lean_lib]]\nname="A"\nglobs=["A"]\n'
        export=b"import A\n\nopen Lean Meta Elab Command\n\ndef exportProjectModules : Array Name := #[\n  `A\n]\n\ndef unchanged := 1\n"
        self.baseline_update({"lakefile.toml":lake,"tools/export/ExportDeps_All.lean":export})
        good=self.g.commit_files(self.base,
            {"lakefile.toml":lake.replace(b'globs=["A"]',b'globs=["A","A.B"]'),
             "tools/export/ExportDeps_All.lean":export.replace(b"import A\n",b"import A\nimport B\n").replace(b"  `A\n",b"  `A,\n  `B\n")},"fixture")
        self.request(self.g,"dot","full",self.base,good)
        for path,data in (("lakefile.toml",lake.replace(b'name="fixture"',b'name="new"')),
                          ("tools/export/ExportDeps_All.lean",b"import A\n#eval IO.println 1\n")):
            target=self.g.commit_files(self.base,{path:data},"bad config")
            with self.assertRaisesRegex(q.QueueError,"MAINTENANCE_REQUIRED"):
                self.request(self.g,"dot","full",self.base,target)

    def test_expired_short_finalization_grant_releases_queue(self):
        b,_=self.full()
        refs=self.g.snapshot()
        s=q.state_at(self.g,refs)
        s["batch"]["created_utc"]="2000-01-01T00:00:00+00:00"
        q.advance(self.g,refs,s,"fixture expired clock")
        view=q.collect(self.g)
        self.assertEqual(view["state"]["phase"],"idle")
        self.assertEqual(view["state"]["history"][-1]["outcome"],"aborted")

    def test_changed_maintenance_requires_exact_independent_manifest(self):
        q.pause(self.g,"owner reviewed maintenance")
        target=self.g.commit_files(self.base,{"AGENTS.md":b"fixture change"},"fixture")
        self.g.cas(q.MAIN,self.base,target) # owner-only fixture maintenance
        with self.assertRaisesRegex(q.QueueError,"requires exact"):
            q.resume(self.g,target,"fixture")
        review=self.root/"review.txt";review.write_text("fixture review only")
        gate=self.root/"maintenance.log"
        tree=self.g.tree(target)
        # Use a normal single-line JSON marker.
        gate.write_text("CNNA_LOCAL_PUBLICATION "+json.dumps({"schema":1,"base":self.base,
                        "target":target,"tree":tree,"status":"STATIC_PASS_ONLY"})+"\n")
        def artifact(p): return {"path":p.name,"sha256":q.sha256(p.read_bytes())}
        m={"schema":1,"base":self.base,"target":target,"tree":tree,"authors":["chatgpt"],
           "reviews":[{"actor":"chatgpt","base":self.base,"target":target,"tree":tree,
                       "decision":"approved","evidence":artifact(review)}],"gate":artifact(gate)}
        mp=self.root/"manifest.json";mp.write_bytes(q.encode(m))
        with self.assertRaisesRegex(q.QueueError,"independent"):
            q.check_maintenance(self.g,mp)
        m["reviews"][0]["actor"]="claude";mp.write_bytes(q.encode(m))
        self.assertEqual(q.check_maintenance(self.g,mp)["target"],target)
        self.assertEqual(q.resume(self.g,target,"fixture",mp)["phase"],"idle")
        self.assertTrue(self.g.has(self.ctl(),f"maintenance/{target}/manifest.json"))

    def test_expiry_cannot_abort_replacement_window(self):
        old,_=self.full()
        control=self.ctl()
        q.abort(self.h,"old grant ended")
        q.begin(self.h,"events")
        new=self.ctl()
        with self.assertRaisesRegex(q.QueueError,"already replaced"):
            q.abort(self.g,"old grant expired",expected_control=control)
        self.assertEqual(self.ctl(),new)
        self.assertEqual(q.status(self.g)["state"]["phase"],"collecting")

    def test_replacement_chain_survives_aborted_reduced_batch_and_further_replacements(self):
        a,_=self.event(self.g,"claude",self.base,change_id="CL-1")
        old=self.request(self.g,"claude","events",self.base,a)
        b,_=self.event(self.g,"claude",self.base,change_id="CL-2")
        successor=self.request(self.g,"claude","events",self.base,b,supersedes=old["request"]["ticket"])
        q.begin(self.g,"events");q.append(self.g,successor["ref"]);q.abort(self.g,"fixture")
        c,_=self.event(self.g,"claude",self.base,change_id="CL-3")
        newest=self.request(self.g,"claude","events",self.base,c,supersedes=successor["request"]["ticket"])
        pending={z["ref"]:z["status"] for z in q.status(self.h)["pending"]}
        self.assertNotIn(old["ref"],pending)
        self.assertEqual(pending[successor["ref"]],"superseded_pending_audit")
        self.assertEqual(pending[newest["ref"]],"eligible")
        q.collect(self.g,seal_when_ready=True);q.abort(self.g,"fixture retry")
        d,_=self.event(self.g,"claude",self.base,change_id="CL-4")
        final=self.request(self.g,"claude","events",self.base,d,supersedes=newest["request"]["ticket"])
        q.collect(self.g,seal_when_ready=True)
        self.assertEqual(q.publish(self.g,self.root/"replacement-chain.log","fixture")["main"],d)
        s=q.status(self.h)
        self.assertEqual({z["ref"]:z["successor"] for z in s["state"]["retired"]},
                         {old["ref"]:successor["ref"],successor["ref"]:newest["ref"],newest["ref"]:final["ref"]})
        self.assertFalse(s["pending"])

    def test_chain_admitted_at_once_then_replaced_after_abort(self):
        tickets=[]
        for i in range(3):
            target,_=self.event(self.g,"chatgpt",self.base,change_id="CL-"+str(i+1))
            tickets.append(self.request(self.g,"chatgpt","events",self.base,target,
                                        supersedes=tickets[-1]["request"]["ticket"] if tickets else None))
        q.collect(self.g,seal_when_ready=True);q.abort(self.g,"fixture")
        target,_=self.event(self.g,"chatgpt",self.base,change_id="CL-4")
        final=self.request(self.g,"chatgpt","events",self.base,target,supersedes=tickets[-1]["request"]["ticket"])
        self.assertEqual(next(z for z in q.status(self.h)["pending"] if z["ref"]==final["ref"])["status"],"eligible")
        q.collect(self.g,seal_when_ready=True)
        self.assertEqual(q.publish(self.g,self.root/"multi-chain.log","fixture")["main"],target)

    def test_aborted_full_intent_can_be_explicitly_replaced_but_not_reopened(self):
        b,old=self.full()
        q.abort(self.g,"fixture")
        new=self.request(self.g,"dot","full_intent",self.base,self.base,supersedes=old["request"]["ticket"])
        self.assertEqual(q.begin(self.g,"full",new["ref"])["batch"]["intent"]["ref"],new["ref"])
        q.abort(self.g,"fixture")
        with self.assertRaisesRegex(q.QueueError,"consumed"):
            q.begin(self.g,"full",old["ref"])

    def test_published_predecessor_cannot_be_replaced(self):
        target,old=self.prep_events()
        q.publish(self.g,self.root/"published.log","fixture")
        newtarget,_=self.event(self.g,"chatgpt",target,change_id="CL-2")
        new=self.request(self.g,"chatgpt","events",target,newtarget,supersedes=old["request"]["ticket"])
        self.assertEqual(next(z for z in q.status(self.g)["pending"] if z["ref"]==new["ref"])["status"],"invalid")

    def test_serial_actor_claims_and_blocking_dependency_keys(self):
        a,_=self.event(self.g,"claude",self.base,change_id="CL-1")
        b,_=self.event(self.h,"claude",self.base,change_id="CL-2")
        ar=self.request(self.g,"claude","events",self.base,a)
        br=self.request(self.h,"claude","events",self.base,b)
        q.begin(self.g,"events");q.append(self.g,ar["ref"])
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.append(self.g,br["ref"])
        q.abort(self.g,"fixture")
        dep=uuid.uuid4().hex
        c,_=self.event(self.g,"claude",self.base,change_id="CL-3",state="verified",blocking_dependencies=[dep])
        d,_=self.event(self.h,"chatgpt",self.base,change_id="CL-4",state="verified",blocking_dependencies=[dep])
        self.request(self.g,"claude","events",self.base,c)
        self.request(self.h,"chatgpt","events",self.base,d)
        self.g.snapshot()
        with self.assertRaisesRegex(q.QueueError,"overlapping"):
            q.composition_allowed(self.g,{"base":self.base,"target":d,"kind":"events"},c)

    def test_export_module_list_additions_and_negative_controls(self):
        old=b"import A\nimport Lean\n-- keep\n\nopen Lean Meta Elab Command\n\ndef exportProjectModules : Array Name := #[\n  `A,\n\n  `Transitive.B\n]\n\ndef unchanged := 1\n"
        new=old.replace(b"import Lean\n",b"import Lean\nimport C\n").replace(b"  `Transitive.B\n",b"  `Transitive.B,\n  `C\n")
        q.additive_export(old,new)
        for bad in (new.replace(b"def unchanged := 1",b"def unchanged := 2"),
                    new.replace(b"  `A,\n",b"  `D,\n"),
                    new.replace(b"  `Transitive.B,",b"  `Transitive.B"),
                    new.replace(b"  `C\n",b"  `C,\n  `C\n"),
                    new.replace(b"import C\n",b"import Unknown\n"),
                    new.replace(b"  `C\n",b"  maliciousExpression\n"),
                    new.replace(b"-- keep",b"-- changed"),
                    new.replace(b"  `A,\n\n  `Transitive.B,",b"  `Transitive.B,\n\n  `A,")):
            with self.subTest(bad=bad):
                with self.assertRaisesRegex(q.QueueError,"MAINTENANCE_REQUIRED"):
                    q.additive_export(old,bad)

    def test_scope_approval_exact_independence_and_retention(self):
        self.baseline_update({q.SCOPE:b'{"records":{}}\n'})
        target=self.g.commit_files(self.base,{q.SCOPE:b'{"records":{"P144":{}}}\n'},"scope fixture")
        with self.assertRaisesRegex(q.QueueError,"require exact independent scope approval"):
            self.request(self.g,"chatgpt","full",self.base,target)
        for reviewer,coauthors in (("chatgpt",()),("claude",("claude",))):
            with self.assertRaisesRegex(q.QueueError,"independent"):
                q.approve_scope(self.g,reviewer,"chatgpt",self.base,target,b"fixture",coauthors)
        review=q.approve_scope(self.g,"claude","chatgpt",self.base,target,b"fixture independent review",push=True)
        binding={k:review[k] for k in ("ref","envelope")}
        other=self.g.commit_files(self.base,{q.SCOPE:b'{"records":{"P145":{}}}\n'},"different scope")
        with self.assertRaisesRegex(q.QueueError,"exact target"):
            q.make_request(self.g,"chatgpt","full",self.base,other,"fixture",scope_approval=binding,scope_authors=["chatgpt"])
        req=q.make_request(self.g,"chatgpt","full",self.base,target,"fixture",push=True,scope_approval=binding,scope_authors=["chatgpt"])
        q.begin(self.h,"full",req["ref"]);q.seal(self.h)
        result=q.publish(self.h,self.root/"scope.log","fixture")
        self.assertEqual(result["main"],target)
        state=q.status(self.g)["state"]
        self.assertEqual(state["history"][-1]["governed_data_bindings"][0]["envelope"],review["envelope"])
        self.assertTrue(self.g.ancestor(review["envelope"],self.ctl()))

    def test_scope_submitter_declaration_blocks_p144_self_review(self):
        self.baseline_update({q.SCOPE:b"{}"})
        target=self.g.commit_files(self.base,{q.SCOPE:b'{"records":{"P144":{}}}'},
                                   "Dot submits ChatGPT contribution")
        declared=["chatgpt","dot"]
        # A contributor omits themselves from the approval.
        false_review=q.approve_scope(self.g,"chatgpt","dot",self.base,target,b"fixture",push=True)
        binding={k:false_review[k] for k in ("ref","envelope")}
        with self.assertRaisesRegex(q.QueueError,"authors differ from submitter declaration"):
            q.make_request(self.g,"dot","full",self.base,target,"fixture",push=True,
                           scope_approval=binding,scope_authors=declared)
        self.assertFalse(any(ref.startswith(q.INBOX) for ref in self.g.snapshot()))
        self.assertEqual(self.main(),self.base)
        honest=q.approve_scope(self.g,"claude","dot",self.base,target,b"independent fixture",
                               coauthors=("chatgpt",),push=True)
        binding={k:honest[k] for k in ("ref","envelope")}
        for malformed in (None,[],["chatgpt"],["dot","chatgpt"],["chatgpt","dot","dot"],
                          ["dot","unknown"],["dot",{}]):
            with self.subTest(declaration=malformed):
                with self.assertRaisesRegex(q.QueueError,"scope author"):
                    q.make_request(self.g,"dot","full",self.base,target,"fixture",push=True,
                                   scope_approval=binding,scope_authors=malformed)
        with self.assertRaisesRegex(q.QueueError,"authors differ from submitter declaration"):
            q.make_request(self.g,"dot","full",self.base,target,"fixture",push=True,
                           scope_approval=binding,scope_authors=["dot"])
        # A low-level Git/connector writer can bypass the submitting CLI.
        # The coordinator must still reject the forged approval binding.
        pending=q.make_request(self.g,"dot","full",self.base,target,"fixture",
                               scope_approval=binding,scope_authors=declared)
        forged={**pending["request"],"scope_approval":{
            k:false_review[k] for k in ("ref","envelope")}}
        badenv=self.g.commit_files(target,{q.REQUEST:q.encode(forged)},"forged request fixture")
        self.g.cas(pending["ref"],None,badenv)
        with self.assertRaisesRegex(q.QueueError,"authors differ from submitter declaration"):
            q.get_request(self.h,self.h.snapshot(),pending["ref"])
        git(self.remote,"update-ref","-d",pending["ref"],badenv)
        self.assertEqual(self.main(),self.base)
        req=q.make_request(self.g,"dot","full",self.base,target,"fixture",push=True,
                           scope_approval=binding,scope_authors=declared)
        self.assertEqual(req["request"]["scope_authors"],declared)
        q.begin(self.h,"full",req["ref"]);q.seal(self.h)
        self.assertEqual(q.publish(self.h,self.root/"p144.log","fixture")["main"],target)
        self.assertEqual(q.status(self.g)["state"]["history"][-1]
                         ["governed_data_bindings"][0]["authors"],declared)

    def test_approval_disappears_before_publish(self):
        self.baseline_update({q.SCOPE:b"{}"})
        target=self.g.commit_files(self.base,{q.SCOPE:b'{"x":1}'},"scope fixture")
        review=q.approve_scope(self.g,"dot","claude",self.base,target,b"fixture",push=True)
        binding={k:review[k] for k in ("ref","envelope")}
        req=q.make_request(self.g,"claude","full",self.base,target,"fixture",push=True,scope_approval=binding,scope_authors=["claude"])
        q.begin(self.g,"full",req["ref"]);q.seal(self.g)
        git(self.remote,"update-ref","-d",review["ref"],review["envelope"])
        with self.assertRaisesRegex(q.QueueError,"scope approval ref missing"):
            q.publish(self.g,self.root/"missing-scope.log","fixture")
        self.assertEqual(self.main(),self.base)

    def test_reconcile_after_next_window_opens_or_main_advances(self):
        target,_=self.prep_events()
        original=self.g.run
        pushed=0
        def race(*args, **kw):
            nonlocal pushed
            r=original(*args,**kw)
            if args[:2]==("push","--porcelain"):
                pushed+=1
                self.assertEqual(r.returncode,0)
                q.begin(self.h,"events")
            return r
        with mock.patch.object(self.g,"run",side_effect=race):
            out=q.publish(self.g,self.root/"race.log","fixture")
        self.assertEqual(pushed,1)
        self.assertEqual(out["transport"]["guarantee"],"receipt_history_and_main_ancestry")
        self.assertNotEqual(self.ctl(),out["control"])
        self.assertEqual(q.reconcile_publication(self.h,target,out["control"])["batch"],out["batch"])
        nexttarget,_=self.event(self.h,"claude",target,change_id="CL-2")
        req=self.request(self.h,"claude","events",target,nexttarget)
        q.append(self.h,req["ref"]);q.seal(self.h)
        q.publish(self.h,self.root/"next.log","fixture")
        self.assertEqual(q.reconcile_publication(self.g,target,out["control"])["refs"][q.MAIN],nexttarget)
        fake=self.g.commit_files(out["control"],{"fake.txt":b"x"},"not published")
        with self.assertRaisesRegex(q.QueueError,"not on canonical first-parent"):
            q.reconcile_publication(self.g,target,fake)
        with self.assertRaisesRegex(q.QueueError,"exact sealed batch"):
            q.reconcile_publication(self.g,nexttarget,out["control"])

    def test_scope_approval_cannot_authorize_workflow_code(self):
        self.baseline_update({q.SCOPE:b"{}"})
        target=self.g.commit_files(self.base,{q.SCOPE:b'{"x":1}',"knowledge/validate_publication.py":b"malicious"},"scope plus code")
        with self.assertRaisesRegex(q.QueueError,"MAINTENANCE_REQUIRED"):
            q.approve_scope(self.g,"claude","chatgpt",self.base,target,b"fixture",push=True)

    def test_retired_scope_approval_is_recoverable_without_live_ref(self):
        self.baseline_update({q.SCOPE:b"{}"})
        requests=[];reviews=[]
        for i in range(3):
            target=self.g.commit_files(self.base,{q.SCOPE:q.encode({"x":i+1})},"scope fixture")
            review=q.approve_scope(self.g,"claude","chatgpt",self.base,target,b"fixture",push=True)
            reviews.append(review)
            req=q.make_request(self.g,"chatgpt","full",self.base,target,"fixture",push=True,
                               scope_approval={k:review[k] for k in ("ref","envelope")},scope_authors=["chatgpt"],
                               supersedes=requests[-1]["request"]["ticket"] if requests else None)
            requests.append(req)
            if i==1:
                q.begin(self.g,"full",req["ref"]);q.abort(self.g,"fixture")
                # Retired predecessor's approval is reachable from control,
                # independent of its now-deleted live ref.
                self.assertTrue(self.g.ancestor(reviews[0]["envelope"],self.ctl()))
                git(self.remote,"update-ref","-d",reviews[0]["ref"],reviews[0]["envelope"])
        q.collect(self.g,seal_when_ready=True)
        self.assertEqual(q.publish(self.g,self.root/"archived-scope.log","fixture")["main"],target)

    def test_duplicate_json_and_missing_final_marker(self):
        with self.assertRaisesRegex(q.QueueError,"duplicate JSON key"):
            q.read_json(b'{"schema":1,"schema":2}',"fixture")
        with self.assertRaisesRegex(q.QueueError,"missing/ambiguous"):
            q.marker(b"no marker\n","events",self.base,self.base,self.g.tree(self.base))


if __name__ == "__main__":
    unittest.main(verbosity=2)
