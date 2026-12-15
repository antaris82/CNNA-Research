from pathlib import Path
import json, hashlib, sqlite3, re, subprocess
from validate_review import change_args, run_review, check_review_args, git, require
base = "a1d0a6ac9dec6bd6d50b93d349bc543c37e9faa7"
digest = "85a201441ff802429f47824341f69c8abf3424f9bb5a49ad654cd4b5c1f2b362"
targets = [["CL-24","a29e0c0e60ee433d8f2019ef0427f7a0","CompletedBranchingRelations","0010",25,64,"ba3a5731c39049beadb90fcf9ede2938"],["CL-90","dff25e69b7f14ba9b880fb223c69cf54","PassiveLayerSupport","0010",13,38,"26cc07f867ec4c78be90e997661b1b46"],["CL-91","4b7389c0c02e46ab9b2eb3843c2354be","ComplementaryCounter","0010",25,57,"9ee49e29ab2746bda76a73e32723f8a5"],["CL-92","081e924926c64561877073143c4eb8a2","EnergyHistoryLag","0009",5,21,"fa3f541a7b3b4c5b93b66356c136fcc9"],["CL-96","9591ad5e697e478da99aeb9227709428","NativeAccessFactor","0010",4,17,"51baa08c980043ab93e15d995341cffe"],["CL-97","3ae70f3a29d54e1f84b0315e8a21f7f4","RayLocalityDescent","0010",4,4,"3d0622b3539f43c3902603d5875f65df"]]
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
require(git("rev-parse","HEAD") == base, "base drift")
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    states={r["id"]:dict(r) for r in db.execute("SELECT * FROM _review_changes")}
r=states["CL-104"]
require(r["status"]=="candidate_ready" and r["author"]=="claude" and r["candidate_digest"]==digest and r["baseline_matches"]==1 and r["latest"]=="830d9929bb4c4f00ab031b5f072e4fa7","CL-104 claim drift")
p=Path("candidates/CL-104/2eb3307c1aff44d09e56ac830512d75d")
require(sha(p/"MANIFEST.json")==digest,"manifest drift")
m=json.loads((p/"MANIFEST.json").read_text())
require(len(m["files"])==9 and all(sha(p/f)==v for f,v in m["files"].items()),"file drift")
commands=[
change_args("chatgpt","CL-104","candidate_verified",resolution_revision=digest,note="Independent targeted native kernel replay: PR 37, exact base 3ed5c56023c49e1063b9b8dbf8ae3d3c01a871a8, head ab3884900a67c9ea4dde74a7c23fd7e91e32ce18, Actions run 49611859023 job 152783050590. CNNA_KERNEL_PASS with all nine manifest files and 134 declarations, 8 axiom-free, 12 Quot.sound, 114 propext plus Quot.sound; independent dump matches author. Source and manifest unchanged on current base; no productive integration or comparison build claimed."),
change_args("chatgpt","CL-104","candidate_accepted",resolution_revision=digest,note="Independent mathematical countercheck of exact sealed candidate recorded in PR 37 (21132 exact rational coordinate checks and source inspection); targeted kernel replay PASS. Two-tick compression, projected-power versus final-read distinction, outlet inverse, no-return and energy ledger accepted at stated native conditional scope. Actual formation, cut-commutant obstruction limitations, continuum comparison and exclusive physical event selection are not inferred. Claude to integrate exact sealed sources with normal receipt and host gates.")
]
allnames=set()
scoped={}
for n,count in [("0009",31),("0010",190)]:
    p=Path("knowledge/config_migrations")/n
    m=json.loads(p.with_suffix(".json").read_text())
    require(all(sha(p/f)==h for f,h in m["evidence"].items()),"migration evidence mismatch")
    run=json.loads((p/"RUN.json").read_text())
    require(run["source_commit"]==m["host_commit"]==m["source_commit"] and all(run[k]==0 for k in ("build_exit","endpoint_exit","export_exit")),"host run binding")
    require("Build completed successfully" in (p/"targeted_build.log").read_text() and (p/"targeted_build.log").read_text().endswith("exit=0\n"),"host build evidence")
    axioms=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(p/"endpoint_probe.log").read_text(),re.M)
    require(len(axioms)==(5 if n=="0009" else 71) and all(set(x.strip() for x in a.split(",") if x.strip())<={"propext","Quot.sound"} for _,a in axioms),"endpoint axiom evidence")
    lines=[x for x in (p/"environment.tsv").read_text().splitlines() if x.startswith("C\t")]
    require(len(lines)==count,"scoped export count")
    scoped[n]=lines
require(sorted(x for x in scoped["0009"] if x.split("\t")[3]=="Phase3_0137.BranchingResolution")==sorted(x for x in scoped["0010"] if x.split("\t")[3]=="Phase3_0137.BranchingResolution"),"old module rows differ")
for cl,claim,module,n,public,count,latest in targets:
    r=states[cl]
    require(r["status"]=="resolved_pending_review" and r["integrator"]=="claude" and r["claim_id"]==claim and r["latest"]==latest,"integration state drift "+cl)
    receipt=Path("knowledge/integrations")/(claim+".json")
    rec=json.loads(receipt.read_text())
    require(rec["candidate_sha256"]==r["candidate_digest"] and rec["change_id"]==cl and rec["build_status"]=="integrated_host_pass","receipt binding")
    require(all(sha(Path(f))==h for f,h in rec["evidence"].items()),"receipt evidence mismatch")
    candidate=Path("candidates")/cl/claim
    require(sha(candidate/"MANIFEST.json")==r["candidate_digest"],"candidate digest mismatch")
    cm=json.loads((candidate/"MANIFEST.json").read_text())
    require(all(sha(candidate/f)==h for f,h in cm["files"].items()),"candidate file mismatch")
    source=Path("PHASE_III/Phase3_0212")/(module+".lean")
    original=(candidate/(module+".lean")).read_bytes().splitlines(keepends=True)
    integrated=source.read_bytes().splitlines(keepends=True)
    marker=[i for i,l in enumerate(integrated) if l.startswith(("-- "+cl+" (claim "+claim+"):").encode())]
    require(len(marker)==1 and integrated[:marker[0]]+integrated[marker[0]+1:]==original,"nonverbatim source")
    integ=json.loads((receipt.with_suffix("")/"INTEGRATION.json").read_text())
    require(sha(source)==integ["source_change"]["new_files"][str(source)],"source hash mismatch")
    require(subprocess.check_output(["git","show",rec["source_commit"]+":"+str(source)])==source.read_bytes(),"host source differs")
    rows=[x for x in (receipt.with_suffix("")/"environment_added.tsv").read_text().splitlines() if x.startswith("C\t")]
    require(len(rows)==count and sorted(rows)==sorted(x for x in scoped[n] if x.split("\t")[3]=="Phase3_0212."+module),"overlay differs")
    names={x.split("\t")[1] for x in rows}
    require(len(names)==count and not names&allnames,"overlay collision")
    allnames|=names
    require(sha(receipt)==r["resolution_revision"],"receipt digest mismatch")
    print("CNNA_INTEGRATION_CHECK",cl,public,count,sha(receipt),flush=True)
    commands.append(change_args("chatgpt",cl,"verified",resolution_revision=sha(receipt),note=f"Independent integration countercheck: {module} equals accepted sealed source byte-for-byte after removal of exactly one added comment. Receipt, all evidence and manifest hashes checked; current source equals recorded host commit. Migration {n} additive registration (reviewed exact source/config diffs); host targeted build exit 0 and {public} public endpoint probes within propext/Quot.sound; {count} overlay rows match actual scoped export exactly, no intra-batch collision, ten old BranchingResolution rows unchanged across migrations. No new full build, full export, external peer review or physical claim. Catalogue record/anchor curation remains separate. Claude to close exact receipt."))
for c in commands: check_review_args(*c)
for c in commands: run_review(*c)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
