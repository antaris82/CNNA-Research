from pathlib import Path
import json, sqlite3, subprocess
from validate_review import require, change_args, run_review
import task_workflow

ROOT=Path.cwd()
CID="CL-104"
DIGEST="85a201441ff802429f47824341f69c8abf3424f9bb5a49ad654cd4b5c1f2b362"
CLAIM="2eb3307c1aff44d09e56ac830512d75d"
PREV="830d9929bb4c4f00ab031b5f072e4fa7"
REPLAY="3ed5c56023c49e1063b9b8dbf8ae3d3c01a871a8"
FOLDER=f"candidates/{CID}/{CLAIM}"
def state():
    with sqlite3.connect(ROOT/"knowledge/RESEARCH.sqlite") as db:
        db.row_factory=sqlite3.Row
        return dict(db.execute("SELECT * FROM _review_changes WHERE id=?",(CID,)).fetchone())
def tree(ref):
    raw=subprocess.check_output(["git","ls-tree","-r","-z",ref])
    result={}
    for entry in raw.split(b"\0"):
        if entry:
            meta,path=entry.split(b"\t",1)
            result[path.decode()]=meta
    return result
old,new=tree(REPLAY),tree("HEAD")
def bound(p):
    return p.startswith(FOLDER+"/") or p in {"lean-toolchain","knowledge/BASELINE.json"} or (p.endswith(".lean") and not p.startswith(("knowledge/","candidates/")) and "export" not in p)
require(all(new.get(p)==v for p,v in old.items() if bound(p)),"replay source or candidate drift")
row=state()
require(row["author"]=="claude" and row["status"]=="candidate_ready" and row["latest"]==PREV and row["candidate_digest"]==DIGEST and row["candidate_dir"]==FOLDER and row["baseline_matches"]==1,"candidate state drift")
actual,build=task_workflow.validate_candidate(ROOT,row,FOLDER,DIGEST,ready=True)
require(actual==DIGEST and build=="isolated_pass","manifest failure")
notes=[
("candidate_verified","Independent ChatGPT native kernel replay: GitHub Actions run 49611859023, job 152783050590, validation PR #37 head ab3884900a67c9ea4dde74a7c23fd7e91e32ce18, exact source base 3ed5c56023c49e1063b9b8dbf8ae3d3c01a871a8. Manifest matched the exact sealed digest; targeted dependency build 1102 jobs PASS; CL104TwoTick and CL104Outlet replayed, all 134 source declarations including private declarations, exact normalized name/visibility and axiom-set equality to sealed author log: 8 no axioms, 12 Quot.sound, 114 propext and Quot.sound. No forbidden axioms. Final validation success. First attempt failed solely on private-name comparison; corrected replay passed. Existing native source and candidate blobs unchanged against replay base; current baseline and manifest gate checked. No full production build."),
("candidate_accepted","Independent mathematical countercheck completed in prior review: actual two-tick compression, distinction from final-only read and return witness; constructed outlet F=L R, global inverse, invariant outgoing family and exact no-return for designated preparation, energy ledger, stationary Gram and minimal dilation. Acceptance is limited to the sealed native statements and their explicit hypotheses. Not dynamical necessity, not finite primitive word generation, not a physical event-selection mechanism, and not the open classical limit bridge. Follow-ups CR-claude-c0b09b0d, CR-claude-19b74b63 and CR-claude-7656f2a1 remain open. Independent kernel evidence in run 49611859023; no integration or final release.")
]
prev=PREV
for status,note in notes:
    run_review(*change_args("chatgpt",CID,status,note=note,resolution_revision=DIGEST))
    row=state()
    require(row["status"]==status and row["candidate_digest"]==DIGEST,"transition mismatch")
    p=ROOT/"knowledge/events/chatgpt"/(row["latest"]+".json")
    event=json.loads(p.read_text())
    require(event["previous"]==prev and event["state"]==status and event["resolution_revision"]==DIGEST and event["actor"]=="chatgpt","event mismatch")
    print("CNNA_VALIDATED_EVENT",json.dumps({"path":str(p.relative_to(ROOT)),"content":p.read_text()},ensure_ascii=False),flush=True)
    prev=row["latest"]
