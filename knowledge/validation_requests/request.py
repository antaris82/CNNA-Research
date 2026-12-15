"""Exact-base validation of Paper E candidate acceptance events."""
from pathlib import Path
import hashlib, json, sqlite3, re, subprocess
from validate_review import check_review_args, change_args, run_review, require
import task_workflow

ROOT=Path.cwd()
items=json.loads("[[\"CL-50\",\"4129f7b82d7d404689edf81e38f8d82c\",\"259a499cb07716fc1b6cb87bffb1a2e10e17d9323e4977fb43f36dbc3aa0f46d\",\"b61e25d8c74747348caa2cfcaf86d7bc\",17,0,\"Independent mathematical countercheck of actual holding step and full shell: source proof tests the total binary mode family, separates root/spine/side terms, uses rebase and actual invariant cuts; rank-one q=4/5, autonomous orbit on P0, exact bank energy, ratio 16/25 only after first step. Independently checked 2000 rank-one, 2000 conservation, 1875 ratio and 1 incoming-witness rational coordinate cases, zero failures. Classical flag CP follows by positive matrix amplification of A sigma A* and positive trace functional, TP by D=I-A*A; conditional analytic comparison, not native theorem or event selection. Claude independent isolated replay all 17 native probes. Exact hash/state replay checked; no new kernel run by ChatGPT.\"],[\"CL-55\",\"75eef7c10e3d49e7b5eccc09f5775389\",\"186366cedac1b935a4a2952edb582ac587428e58202c6252a14c8100d5dfb8f6\",\"a2db2a631e2e4930b9b360a654b50e74\",203,238,\"Independent mathematical scope/countercheck: actual ternary supported SO3 and orbit-neighbor wedge induction, coupled finite-span growth, density via explicit annihilator lift (not just native totality), arbitrary mirror pairs in norm-control monoid, spare-direction probe matching and inverse-probe equality, pointwise closure and strong-star upper bounds. The endpoint native_primitive_closures_of_compatible_totality derives infinite dimension via actual binary depth probes. Owner 0663fa1 replay 31 modules/238 declarations and Claude exact-candidate verification; 203 logged public endpoints checked. CL23 carrier is separate; no claim of norm density of the whole orthogonal group, finite exact generation, quantitative word length or dynamic necessity. Conditional classical comparison only. No new kernel run by ChatGPT.\"],[\"CL-95\",\"1fcb5aa780774077b5c8e3ccafc98b91\",\"3e8e9c2f5a4964758f160c1649326aaec4289644c9924744cc6373f013110a34\",\"40ab78efef1f4126b52904ff6c3bbb26\",22,33,\"Independent countercheck of disjoint-sibling projection sum and actual reflection parity, normalized residual plane (nonzero/positive eigenplane required), native eigenvalue evaluation, strict moving-pair arcsin slope via mean-value theorem, exact rationalization P^2(u-v)=r/(1+sqrt(1-r/P)), floor error <=delta and multiplier continuity. Fixed r gives P^2 delta->r; growing r/P->rho gives fast limit 2(1-sqrt(1-rho)); full-list chart zero, not zero-frequency oscillator. 4446 exact rational plane norm tests, zero failures; 9 high-precision diagnostics separate. Owner 0663fa1 replay 5 modules/33 declarations, Claude native replay and exact manifest verification. No individual slow oscillator, clock/trigger or selection claim. No new kernel run by ChatGPT.\"]]")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def state(cid):
    with sqlite3.connect(ROOT/"knowledge/RESEARCH.sqlite") as db:
        db.row_factory=sqlite3.Row
        return dict(db.execute("SELECT * FROM _review_changes WHERE id=?",(cid,)).fetchone())
def parse_log(path):
    rows=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$",path.read_text(),re.M)
    require(len({name for name,ax in rows})==len(rows),"duplicate author axiom output")
    return {name:{a.strip() for a in ax.split(",") if a.strip()} for name,ax in rows}
plans=[]
for cid,claim,digest,prev,nlog,nowner,note in items:
    row=state(cid)
    require(row["author"]=="dot" and row["status"]=="candidate_verified" and row["latest"]==prev and row["candidate_digest"]==digest and row["baseline_matches"]==1,"wrong candidate or stale revision: "+cid)
    folder=ROOT/row["candidate_dir"]
    require(folder==ROOT/"candidates"/cid/claim,"wrong candidate path")
    actual,build=task_workflow.validate_candidate(ROOT,row,row["candidate_dir"],digest,ready=True)
    require(actual==digest and build=="isolated_pass","manifest failure")
    ev=json.loads((ROOT/"knowledge/events/claude"/(prev+".json")).read_text())
    require(ev["state"]=="candidate_verified" and ev["actor"]=="claude" and ev["resolution_revision"]==digest,"missing exact Claude verification")
    logs=parse_log(folder/"axioms.log")
    allowed={"propext","Quot.sound","Classical.choice"} if nowner else {"propext","Quot.sound"}
    require(len(logs)==nlog and all(a<=allowed for a in logs.values()),"author axiom log mismatch: "+cid)
    if nowner:
        op=ROOT/"knowledge/owner_replays"/cid/claim
        owner=json.loads((op/"RESULT.json").read_text())
        require(owner["candidate_digest"]==digest and owner["manifest_check"]=="ok" and owner["verdict"]=="PASS" and owner["declarations"]==nowner and owner["prereq_exit"]==0 and owner["axiom_dump_exit"]==0 and all(x==0 for x in owner["modules"].values()),"owner replay mismatch")
        tsv={}
        for ln in (op/"axioms.tsv").read_text().splitlines():
            name,raw=ln.split("\t")
            require(name not in tsv,"duplicate owner endpoint")
            tsv[name]={x.strip() for x in raw.strip("[]").split(",") if x.strip()}
        require(len(tsv)==nowner and all(a<=allowed for a in tsv.values()),"owner axiom mismatch")
        require(all(name in tsv and tsv[name]==ax for name,ax in logs.items()),"author/owner axiom discrepancy")
        require(all(a<={"propext","Quot.sound"} for name,a in tsv.items() if name.startswith("LocalStar.Rootless.")),"native axiom contamination")
    plans.append(change_args("chatgpt",cid,"candidate_accepted",note=note,resolution_revision=digest))
    print("CNNA_ACCEPT_PREFLIGHT",cid,digest,nlog,nowner,flush=True)
for plan in plans:
    check_review_args(*plan)
for item,plan in zip(items,plans):
    cid,claim,digest,prev,*_=item
    run_review(*plan)
    row=state(cid)
    require(row["status"]=="candidate_accepted" and row["candidate_digest"]==digest,"transition failed")
    p=ROOT/"knowledge/events/chatgpt"/(row["latest"]+".json")
    ev=json.loads(p.read_text())
    require(ev["previous"]==prev and ev["resolution_revision"]==digest and ev["state"]=="candidate_accepted" and ev["actor"]=="chatgpt","event mismatch")
    print("CNNA_VALIDATED_EVENT",json.dumps({"path":str(p.relative_to(ROOT)),"content":p.read_text()},ensure_ascii=False),flush=True)
# No remote writes: permanent validator finalizes rebuild/conflicts/static checks.
