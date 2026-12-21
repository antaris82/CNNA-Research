"""Revision-bound Batch 8 catalogue/source crosswalk; no writes to the repository."""
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import sys

BASE="67d9454321d3f6b078fa38d81b950207e6676a5a"
TREE="ba2290781b1055bdb983a6055feb241e50c8baa4"
BATCH=Path("knowledge/integrations/batch8-cl219-cl237")
SCOPES=[
("CL-219","positive_stride_classification","Exact arity and stride classification for the prescribed parent/child read; not a physical clock."),
("CL-220","signed_divergence","Identical finite observation prefixes can hide subsequent opposite signed reads; not click selection."),
("CL-221","sharp_two_phase","Sharp phase prediction bound on the resonant preparations; not a selected phase."),
("CL-222","tolerance_iff","Joint read accuracy for two specified returns; not arbitrary composed transport."),
("CL-223","paired_outputs","Paired contrast output identity under the specified split for pairing-preserving actions; not global dissipation."),
("CL-224","optimal_uniform_rate","Sharp rate for alternating minimization of joined quadratic energy; not physical damping."),
("CL-225","optimal_iff","Conditional minimax prediction from one parent read; not an intrinsic sampling rule."),
("CL-226","cauchy_from_budget","Cauchy conclusion requires a tail energy budget; stable regional reading alone is insufficient."),
("CL-227","no_phase_update","Selected child-phase observation does not determine the one-step update; not a claim about all full histories."),
("CL-228","exact_return_error","An exactly returned hidden contrast can cause a nonzero read defect; not irreversibility."),
("CL-229","optimal_uniform_iff","Worst-state error for full-carrier sign approximation; not exclusion of pointwise convergence."),
("CL-230","criterion","Sign-tail criterion on the actual common carrier; not claim of uniform convergence over the unit sphere."),
("CL-231","words_iff","Parity criterion in vanishing word-cost comparison; not existence of a common nontrivial limit."),
("CL-232","no_recurrent_limit","Recurrent visit schedule can prevent strong convergence; stable regional reads not excluded."),
("CL-233","exact_threshold","A fixed-source threshold for the stated growing-arity powers; no general variable-root clock."),
("CL-234","future_iff","Sufficiency of mixed read histories under the prescribed operators; not global state recovery."),
("CL-235","full_budget","Joint error allowance bounds deviation from midpoint; not an emergent scheduler."),
("CL-236","exact_budget","Completing the square on common read gives the exact excess error; not dynamical selection."),
("CL-237","no_adaptive_finite_clearance","Specific hidden-state conflict survives finite choices of the two given turns; not impossibility for all feedback."),
]

def git(*a): return subprocess.check_output(["git", *a])
def sha(b): return hashlib.sha256(b).hexdigest()
def tracked(p):
    b=Path(p).read_bytes()
    assert b==git("show",f"{BASE}:{p}"),p
    return b
def dump(out,name,h,rows):
    with (out/name).open("w",newline="") as f:
        w=csv.writer(f,delimiter="\t",lineterminator="\n")
        w.writerow(h.split());w.writerows(rows)

def main(out):
    assert git("rev-parse","HEAD").decode().strip()==BASE
    assert git("rev-parse","HEAD^{tree}").decode().strip()==TREE
    c=sqlite3.connect("file:knowledge/RESEARCH.sqlite?mode=ro",uri=True)
    c.row_factory=sqlite3.Row
    batch=json.loads(tracked(BATCH/"INTEGRATION.json"))
    mods,owners=batch["modules"],batch["module_change"]
    assert set(mods)==set(owners)
    assert set(batch["changes"])=={cl for cl,*_ in SCOPES}
    sources=list(csv.DictReader(tracked(BATCH/"MODULE_MAP.tsv").decode().splitlines(),delimiter="\t"))
    bymod={r["module"]:r for r in sources}
    assert len(bymod)==len(sources)
    assert {m for m,r in bymod.items() if r["disposition"]=="register"}==set(mods)
    for m,r in bymod.items():
        assert sha(tracked(r["path"]))==r["registered_sha256"],m
        assert sha(tracked(r["proved_source"]))==r["proved_sha256"],m
    receipts, claims, modules, anchors, endpoints=[],[],[],[],[]
    for cl,suffix,scope in SCOPES:
        pr,=c.execute("select * from _review_changes where id=?",(cl,))
        rp=Path(pr["integration_receipt"])
        receipt=json.loads(tracked(rp))
        assert receipt["change_id"]==cl and receipt["candidate_sha256"]==batch["changes"][cl]
        assert receipt["source_commit"]==batch["host_commit"]
        for p,d in receipt["evidence"].items():
            assert sha(tracked(p))==d,p
        bound=rp.with_suffix("")
        binding=json.loads(tracked(bound/"bindings.json"))
        ms={m for m in mods if owners[m]==cl}
        assert ms==set(binding["new_modules"])
        env=list(csv.DictReader(tracked(bound/"environment_added.tsv").decode().splitlines(),delimiter="\t"))
        env_by={(r["module"],r["name"]):r for r in env if r["record"]=="C"}
        assert len(env_by)==len(env) and {m for m,_ in env_by}==ms
        picked=[]; counts=Counter(); linked=set()
        for m in sorted(ms):
            src=tracked(mods[m]); lines=src.decode().splitlines(); d=sha(src)
            e,=c.execute("select * from module_queue where module=?",(m,))
            assert (e["source_sha256"],e["path"],e["layer"])==(d,mods[m],"native")
            assert d==binding["source_hashes"][m]
            rows=list(c.execute("select a.*,r.release_status,i.identity_mode,i.binding_completeness from anchors a left join _review_status r on a.anchor_id=r.target_id and r.target_kind='anchor' left join _review_identity i on a.anchor_id=i.target_id and i.target_kind='anchor' where a.module=? order by a.line,a.anchor_id",(m,)))
            assert len(rows)==int(e["canonical_anchor_count"])
            ml=0
            for a in rows:
                aid=a["anchor_id"]; lo,hi=int(a["line"]),int(a["end_line"])
                assert a["source_sha256"]==d and a["path"]==mods[m]
                assert 0<lo<=hi<=len(lines) and "\n".join(lines[lo-1:hi]).strip()==a["source"].strip(),aid
                k=env_by[(m,aid)]
                assert (k["typeHash"],k["valueHash"])==(a["type_hash"],a["value_hash"]),aid
                links=[r[0] for r in c.execute("select record_id from record_anchor_links where anchor_id=? order by record_id",(aid,))]
                linked.update(links);ml+=len(links)
                counts[a["release_status"]]+=1
                anchors.append((cl,m,aid,lo,hi,a["type_hash"],a["value_hash"],a["release_status"],";".join(links)))
                if a["kind"]=="theorem" and aid.endswith("."+suffix):
                    if cl!="CL-227" or m.endswith(".CL227ChildReadObstruction"):
                        picked.append([cl,m,aid,a["path"],lo,hi,scope,a["statement"]])
            modules.append((cl,m,mods[m],d,len(rows),ml,e["status"],e["semantic_complete"]))
        ep,=picked
        endpoints.append(ep)
        for rid in receipt["catalogue_records"]:
            status,=c.execute("select r.topic,s.catalogue_review_status,s.paper_status from records r join _review_status s on r.id=s.target_id where r.id=? and s.target_kind='record'",(rid,))
            receipts.append((cl,rp.as_posix(),pr["status"],rid,*status,int(rid in linked)))
        claims.append((cl,pr["status"],len(ms),sum(counts.values()),len(env_by),";".join(sorted(linked)),json.dumps(counts,sort_keys=True)))
    assert len(anchors)==len({r[2] for r in anchors})==batch["anchors"]
    dump(out,"claims.tsv","claim state new_modules anchors host_constants direct_record_ids public_anchor_status_counts",claims)
    dump(out,"modules.tsv","claim module path sha256 anchors direct_links inventory_status semantic_complete",modules)
    dump(out,"anchors.tsv","claim module anchor start end type_hash value_hash release_state record_ids",anchors)
    dump(out,"endpoints.tsv","claim module anchor path start end proposed_scope statement",endpoints)
    dump(out,"receipts.tsv","claim receipt state contextual_record topic catalogue_review_status paper_status direct_link_to_claim",receipts)
    print(f"BASE {BASE} TREE {TREE}")
    print("Receipt-bound claims",len(claims),"candidate/source mappings",len(sources),"new modules",len(modules))
    print("Source and receipt-matched catalogue anchors",len(anchors))
    print("Anchor states",dict(Counter(a[7] for a in anchors)))
    print("Anchors with any direct record link",sum(bool(a[8]) for a in anchors))
    print("Scoped endpoint proposals",len(endpoints))
    print("Statuses",dict(Counter(x[1] for x in claims)))
    print("BATCH8_CATALOGUE_CROSSWALK_PASS")
if __name__=="__main__": main(Path(sys.argv[1]))
