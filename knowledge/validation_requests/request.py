from pathlib import Path
import json, hashlib, sqlite3, re
from validate_review import review_args, run_review, check_review_args, git, require
base="34fa4e38a68bf1511418566902950771fb67ce05"
targets=[["P97","a9b357fd1160e9f46cc45b0b29d4a4add86f906fbc9f836a486421dc4129d846","569fd13a21b8481291d0ec476fb6536b",21,"Read actual 21 native endpoint statements and Claude exact approval. Native stage coordinates in ResponseGenesisLongitudinalStageCoordinates are v_k=(-k,1 repeated k,0 repeated 4-k), k=1..4. Normalization Q_k=v_k v_k^T/[k(k+1)] and nested pairing k(l+1) yield [Q_(k+1),Q_k]=(v_(k+1)v_k^T-v_k v_(k+1)^T)/(k+1)^2; independently checked all 28 nonempty one-child birth pairs in four-child star using exact SymPy rationals. For W12,W23,W34 and brackets [W12,W23],[W12,W34],[W23,W34], the six-by-six matrix of upper leaf-triangle entries (12,13,14,23,24,34) has exact determinant 1/331776 and rank six, all six skew and row-zero. Leaf triangle determines center column by row-zero, then center row by skew, hence spans the entire SkewGauge; Lie closure includes all six and is contained in the carrier. Actual triplet endpoint retains all stated nested birth hypotheses. Stage P,Q are mutually orthogonal idempotents, so (Q-P)^2=P+Q (stage unit, not I); mixed blocks X=PRQ,Y=QRP have X²=Y²=0, (X-Y)^2=-(X+Y)^2, and Q-P anticommutes with their difference. G579 mixed singleton nonzero symmetric, impossible in skew carrier over QStar. CL-85 real so(4) comparison explicitly outside native scope, no rational-to-real surjectivity or physical Lorentz interpretation. No literature novelty claim."]]
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
require(git("rev-parse","HEAD")==base,"base drift")
commands=[]
policy=json.loads(Path("knowledge/paper_scope.json").read_text())["profiles"]
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    for id,rev,approval,n,note in targets:
        row=db.execute("SELECT * FROM _review_status WHERE target_kind='record' AND target_id=?",(id,)).fetchone()
        require(row is not None and row["revision"]==rev and row["claude_event"]==approval and row["claude_status"]=="approved" and row["release_status"]=="awaiting_countercheck" and row["source_matches"]==1,"profile drift "+id)
        ev=json.loads((Path("knowledge/events/claude")/(approval+".json")).read_text())
        require(ev["actor"]=="claude" and ev["phase"]=="review" and ev["target_id"]==id and ev["revision"]==rev and ev["state"]=="approved","approval mismatch "+id)
        require(policy[id]["revision"]==rev and policy[id]["classification"]=="native_complete","paper policy drift "+id)
        links=list(db.execute("SELECT p.change_id,p.link_role,ch.status FROM _review_paper_obligations p LEFT JOIN _review_changes ch ON ch.id=p.change_id WHERE p.record_id=?",(id,)))
        require(all(r["status"]=="closed" or r["link_role"]=="open_extension" for r in links),"unresolved proof "+id)
        anchors=list(db.execute("SELECT a.anchor_id,a.layer,a.path,a.source_sha256 FROM record_anchor_links l JOIN anchors a ON a.anchor_id=l.anchor_id WHERE l.record_id=?",(id,)))
        require(len(anchors)==n and all(a["layer"]=="native" and sha(Path(a["path"]))==a["source_sha256"] for a in anchors),"anchor mismatch "+id)
        print("CNNA_PROFILE_COUNTERCHECK",id,rev,approval,n,flush=True)
        commands.append(review_args("chatgpt","countercheck","record",id,rev,"confirmed",approval=approval,note=note+" Exact current approval and native source-bound anchors checked; required proof closed. No fresh kernel run or external peer review. Internal paper gate only."))
for c in commands: check_review_args(*c)
for c in commands: run_review(*c)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
