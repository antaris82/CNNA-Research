"""Synthetic positive and fail-closed regression fixtures."""
import copy
import unittest
import scoped_reopen as s


class ScopeTests(unittest.TestCase):
    def setUp(self):
        target="CL-27"
        latest="a"*32
        claim="b"*32
        base="1"*40
        head="2"*40
        m={"schema":2,"operation":"reopen_integration_blocked","base_sha":base,"target":target,
           "latest":latest,"claim":claim,"candidate_digest":"c"*64,
           "note":"Reopen with unchanged statements and unchanged axiom gate.",
           "evidence":{"knowledge/reports/QA.md":"d"*64}}
        scope={"row":{"id":target,"status":"integration_blocked","latest":latest,
               "claim_id":claim,"candidate_digest":"c"*64,"resolution_revision":"c"*64,
               "baseline_matches":1,"assignee":None},"obligation":{"id":target},"children":[],
               "related_targets":[target],"related_events":[latest,claim]}
        before={"policy":s.POLICY,"commit":base,"tree":"3"*40,"scope":scope,
                "gate":{"conflicts":0,"unbound":0,"worker_blocked":0}}
        current=copy.deepcopy(before)
        current.update(commit=head,tree="4"*40)
        out={"schema":1,"type":"change","actor":"chatgpt","id":"e"*32,
             "created_utc":"2026-12-16T00:00:00Z","change_id":target,"state":"open",
             "note":m["note"],"previous":latest,"claim_id":claim,"resolution_revision":None}
        content=s.canonical(out)+"\n"
        old=[self.entry("knowledge/reports/QA.md","f"*40),
             self.entry("knowledge/events/claude/"+latest+".json","a"*40)]
        self.p={"receipt":{"policy":s.POLICY,"manifest":m,"before":before,
                "path":"knowledge/events/chatgpt/"+out["id"]+".json","content":content,
                "sha256":s.sha(content.encode())},"current":current,"head_sha":head,
                "comparison":{"base_commit":{"sha":base},"merge_base_commit":{"sha":base},"status":"ahead"},
                "base_tree":{"sha":"3"*40,"truncated":False,"tree":old},
                "current_tree":{"sha":"4"*40,"truncated":False,"tree":copy.deepcopy(old)},
                "added_events":{}}

    def entry(self,path,h,mode="100644"):
        return {"path":path,"sha":h,"mode":mode,"type":"blob"}

    def add(self,actor="dot",target="CL-108",state="in_progress",eid="8"*32,**kw):
        e={"schema":1,"type":"change","actor":actor,"id":eid,"change_id":target,
           "state":state,"note":"Independent task."}
        e.update(kw)
        path=f"knowledge/events/{actor}/{eid}.json"
        raw=s.canonical(e)+"\n"
        self.p["added_events"][path]=raw
        self.p["current_tree"]["tree"].append(self.entry(path,s.blob(raw.encode())))

    def rejected(self):
        with self.assertRaises((ValueError,KeyError,TypeError)):
            s.verify(self.p)

    def test_allowed_submission(self):
        self.add()
        self.add(state="candidate_ready",eid="9"*32,claim_id="8"*32,
                 candidate_dir="candidates/CL-108/"+"8"*32)
        self.p["current_tree"]["tree"].append(self.entry(
            "candidates/CL-108/"+"8"*32+"/Proof.lean","7"*40))
        r=s.verify(self.p)
        self.assertEqual(r["expected_main"],self.p["head_sha"])
        self.assertEqual(r["allowed_additions"],3)
        self.assertEqual(r["content"],self.p["receipt"]["content"])

    def test_allowed_verification(self):
        self.add(actor="claude",state="candidate_verified")
        self.assertEqual(s.verify(self.p)["allowed_additions"],1)

    def test_target(self):
        self.add(target="CL-27")
        self.rejected()

    def test_reference(self):
        self.add(previous="a"*32)
        self.rejected()

    def test_note(self):
        self.add(note="Depends on CL-27.")
        self.rejected()

    def test_unknown_transition(self):
        self.add(actor="claude",state="closed")
        self.rejected()

    def test_mutation(self):
        self.p["current_tree"]["tree"][0]["sha"]="0"*40
        self.rejected()

    def test_deleted_history(self):
        self.p["current_tree"]["tree"].pop()
        self.rejected()

    def test_new_rules(self):
        self.p["current_tree"]["tree"].append(self.entry("knowledge/new_policy.py","0"*40))
        self.rejected()

    def test_catalogue(self):
        self.p["current_tree"]["tree"].append(self.entry("knowledge/catalogue_events/chatgpt/new.json","0"*40))
        self.rejected()

    def test_unbound_candidate(self):
        self.p["current_tree"]["tree"].append(self.entry("candidates/CL-108/"+"8"*32+"/Proof.lean","0"*40))
        self.rejected()

    def test_existing_directory(self):
        d="candidates/CL-108/"+"8"*32
        x=self.entry(d+"/Existing.lean","0"*40)
        self.p["base_tree"]["tree"].append(x)
        self.p["current_tree"]["tree"].append(copy.deepcopy(x))
        self.add(state="candidate_ready",claim_id="8"*32,candidate_dir=d)
        self.rejected()

    def test_symlink(self):
        d="candidates/CL-108/"+"8"*32
        self.add(state="candidate_ready",claim_id="8"*32,candidate_dir=d)
        self.p["current_tree"]["tree"].append(self.entry(d+"/Proof.lean","0"*40,"120000"))
        self.rejected()

    def test_truncated(self):
        self.p["current_tree"]["truncated"]=True
        self.rejected()

    def test_missing_bytes(self):
        self.add()
        self.p["added_events"].clear()
        self.rejected()

    def test_blob_drift(self):
        self.add()
        self.p["added_events"][next(iter(self.p["added_events"]))]+=" "
        self.rejected()

    def test_scope(self):
        self.p["current"]["scope"]["row"]["candidate_digest"]="0"*64
        self.rejected()

    def test_gate(self):
        for k in self.p["current"]["gate"]:
            with self.subTest(k=k):
                self.p["current"]["gate"][k]=1
                self.rejected()
                self.p["current"]["gate"][k]=0

    def test_payload(self):
        self.p["receipt"]["content"]+=" "
        self.rejected()

    def test_ancestry(self):
        self.p["comparison"]["merge_base_commit"]["sha"]="0"*40
        self.rejected()

    def test_wrong_operation(self):
        self.p["receipt"]["manifest"]["operation"]="candidate_accepted"
        self.rejected()

    def test_no_evidence(self):
        self.p["receipt"]["manifest"]["evidence"]={}
        self.rejected()

    def test_event_id_collision(self):
        self.p["current_tree"]["tree"].append(self.entry("knowledge/events/dot/"+"e"*32+".json","0"*40))
        self.rejected()


if __name__=="__main__":
    unittest.main()
