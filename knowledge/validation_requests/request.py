from pathlib import Path
import json, hashlib, sqlite3, re, subprocess, gzip
from validate_review import change_args, run_review, check_review_args, git, require
base="2671866bd5814706e494c44460485877bf3a642e"
targets=[["CL-109","fb38b75102774816984d44a31b4065e0","af5f9003907d4ef1a5cf0eb1b2424208",254,79,["C109Feeder","C109Trace","C109Clock","C109Main"]],["CL-31","b841d5ee6bae49b6bef4eb70835e0b81","8e762252f53a45bab78a2e3c2b353c6f",31,12,["DtNPerturbation"]],["CL-34","7378af30301b4652b98cdcf4c6fb5ffa","feadfe9a5dab4085a910d0a8f48f9b1f",41,25,["CriticalShellMoment"]],["CL-74","93f84dc92ea24f49805d4023a2707fd2","f6033bf5151d46ea9734656f37578555",39,16,["TripodIsospectral"]],["CR-claude-1aefefb3faf9470d98c9dcfe1e20cd46","259bfd05aa5749bda1d58a7354f2d944","887bb446091f4fe3bc253a10cc8c6691",39,25,["CR1aefTrace"]],["CL-51","fd964c16419e4d93997dc6f9b1df2ba2","c61ac72e323f4a53aef2c96e75b9f914",69,19,["PhaseInstrument"]]]
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
require(git("rev-parse","HEAD")==base,"base drift")
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    states={r["id"]:dict(r) for r in db.execute("SELECT * FROM _review_changes")}
    legacy=db.execute("SELECT content FROM workflow_legacy_change_document WHERE id='UR12'").fetchone()[0]
    for key in ("CL-01","CL-02","CL-04","CL-07","CL-08","CL-17"):
        require(states[key]["status"]=="needs_triage" and states[key]["latest"] is None and "## "+key+" " in legacy,"triage drift "+key)
    mq={r["module"]:dict(r) for r in db.execute("SELECT * FROM module_queue")}
d=Path("knowledge/config_migrations/0013")
m=json.loads(d.with_suffix(".json").read_text())
prev=Path("knowledge/config_migrations/0012.json")
require(m["previous"]==sha(prev) and m["old_hashes"]==json.loads(prev.read_text())["new_hashes"],"migration chain mismatch")
require(all(sha(d/f)==h for f,h in m["evidence"].items()),"migration evidence mismatch")
run=json.loads((d/"RUN.json").read_text())
host=run["source_commit"]
require(host==m["host_commit"]==m["source_commit"] and all(run[k]==0 for k in ("build_exit","endpoint_exit","export_exit")),"host run binding")
prep=json.loads((d/"PREPARATION.json").read_text())
require(prep["source_commit"]==host and prep["worktree_clean"] is True,"host not clean")
log=(d/"targeted_build.log").read_text()
require("Build completed successfully (1123 jobs)." in log and log.rstrip().endswith("exit=0") and not re.search(r"^(warning|error):",log,re.M),"build evidence")
probes=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/"endpoint_probe.log").read_text(),re.M)
require(len(probes)==177 and len({name for name,_ in probes})==177 and all({x.strip() for x in a.split(",") if x.strip()}<={"propext","Quot.sound"} for _,a in probes),"endpoint evidence")
def rows(p):
    return [l for l in p.read_text().splitlines() if l.startswith("C\t")]
oldmod="Phase3_0137.BranchingResolution"
env=rows(d/"environment.tsv")
old=rows(prev.with_suffix("")/"environment.tsv")
require(len(env)==483 and sorted(l for l in env if l.split("\t")[3]==oldmod)==sorted(l for l in old if l.split("\t")[3]==oldmod),"old export changed")
require((d/"environment.tsv").read_text().rstrip().endswith("SCOPED PROJECT AXIOMS PASS: 483 non-audit constants; 0 audit constants; 0 audit constants with Classical.choice"),"scoped gate")
delta=json.loads(Path("knowledge/catalogue_events/claude/b53ac4ea14c84dfc92149c71073c1389.json").read_text())
require(set(delta["tables"])=={"anchors","module_queue"} and all(not t["delete"] for t in delta["tables"].values()),"nonadditive catalogue")
def dictrows(t):
    return [dict(zip(t["columns"],r)) for r in t["insert"]]
anchors=dictrows(delta["tables"]["anchors"])
modules=dictrows(delta["tables"]["module_queue"])
require(len(anchors)==176 and len(modules)==9 and {a["module"] for a in modules}==set(m["modules"]),"catalogue counts")
require({a["anchor_id"] for a in anchors}=={n for n,_ in probes}-{"LocalStar.Rootless.c31Max.eq_def"},"probe coverage")
envmap={l.split("\t")[1]:l.split("\t") for l in env}
for a in anchors:
    e=envmap[a["anchor_id"]]
    require(a["layer"]=="native" and a["module"]==e[3] and str(a["type_hash"])==e[6] and str(a["value_hash"])==e[7] and sha(Path(a["path"]))==a["source_sha256"],"anchor binding "+a["anchor_id"])
commands=[]
overlay=[]
paths=[]
for cl,claim,latest,count,na,mods in targets:
    r=states[cl]
    require(r["status"]=="resolved_pending_review" and r["integrator"]=="claude" and r["claim_id"]==claim and r["latest"]==latest,"integration drift "+cl)
    recpath=Path("knowledge/integrations")/(claim+".json")
    rec=json.loads(recpath.read_text())
    require(rec["change_id"]==cl and rec["candidate_sha256"]==r["candidate_digest"] and rec["source_commit"]==host and rec["build_status"]=="integrated_host_pass","receipt binding "+cl)
    require(sha(recpath)==r["resolution_revision"] and all(sha(Path(f))==h for f,h in rec["evidence"].items()),"receipt evidence mismatch "+cl)
    p=Path("candidates")/cl/claim
    require(sha(p/"MANIFEST.json")==r["candidate_digest"],"candidate digest mismatch "+cl)
    manifest=json.loads((p/"MANIFEST.json").read_text())
    require(all(sha(p/f)==h for f,h in manifest["files"].items()),"candidate file mismatch "+cl)
    integ=json.loads((recpath.with_suffix("")/"INTEGRATION.json").read_text())
    for mod in mods:
        source=Path("PHASE_III/Phase3_0212")/(mod+".lean")
        paths.append(str(source))
        require(sha(source)==integ["source_change"]["new_files"][str(source)] and subprocess.check_output(["git","show",host+":"+str(source)])==source.read_bytes(),"host/source mismatch "+mod)
        original=(p/(mod+".lean")).read_bytes()
        for other in mods:
            original=original.replace(("import "+other+"\n").encode(),("import Phase3_0212."+other+"\n").encode())
        lines=source.read_bytes().splitlines(keepends=True)
        prefix=cl if not cl.startswith("CR-claude-") else "CR-claude-1aefefb3"
        comments=[l for l in lines if l.startswith(("-- "+prefix+" (claim "+claim+"):").encode())]
        require(len(comments)==1 and b"".join(l for l in lines if l!=comments[0])==original,"nonverbatim source "+mod)
    part=rows(recpath.with_suffix("")/"environment_added.tsv")
    ownmods={"Phase3_0212."+mod for mod in mods}
    require(len(part)==count and all(l.split("\t")[3] in ownmods for l in part),"overlay module/count mismatch "+cl)
    overlay.extend(part)
    ownanchors=[a for a in anchors if a["module"] in ownmods]
    require(len(ownanchors)==na,"anchor count "+cl)
    identity=json.loads((recpath.with_suffix("")/"revision_identity_report.json").read_text())
    require(len(identity["new_targets"])==na+len(mods) and not any(identity[k] for k in ("removed_targets","revision_changed","release_status_changed")),"reported identity changes "+cl)
    print("CNNA_INTEGRATION_CHECK",cl,na,count,sha(recpath),flush=True)
    commands.append(change_args("chatgpt",cl,"verified",resolution_revision=sha(recpath),note=f"Independent batch 0013 integration countercheck: {len(mods)} exact accepted native source module(s) match host after only documented header and intra-candidate import changes; receipt and migration hashes checked, 1123-job host build exit 0, 177 allowed axiom probes across batch, {count} overlay rows and {na} source-bound catalogue anchors for this task. All 473 new rows equal union of scoped overlays, 10 prior BranchingResolution rows identical; catalogue insert-only, auto-generated c31Max.eq_def probed but not source-anchored. No fresh full build, physical claim or paper release; record-link curation separate. Claude to close exact receipt."))
require(len(overlay)==473 and len({l.split("\t")[1] for l in overlay})==473 and sorted(overlay)==sorted(l for l in env if l.split("\t")[3]!=oldmod),"overlay union mismatch")
before=m["before_commit"]
require(set(subprocess.check_output(["git","diff","--name-only",before,host],text=True).splitlines())==set(paths+["lakefile.toml","tools/export/ExportDeps_All.lean"]),"unexpected host delta")
for f in ("lakefile.toml","tools/export/ExportDeps_All.lean"):
    oldbytes=subprocess.check_output(["git","show",before+":"+f])
    new=subprocess.check_output(["git","show",host+":"+f])
    require(hashlib.sha256(oldbytes).hexdigest()==m["old_hashes"][f] and hashlib.sha256(new).hexdigest()==m["new_hashes"][f],"config hash mismatch")
    for full in m["modules"]:
        edits=[(',"'+full+'"').encode()] if f=="lakefile.toml" else [('import '+full+'\n').encode(),(',\n  `'+full).encode()]
        for edit in edits:
            require(new.count(edit)==1,"registration mismatch "+full)
            new=new.replace(edit,b"")
    require(new==oldbytes,"nonadditive config "+f)
# Legacy triage: archived original instructions, actual current names, no rewriting history.
pairs=[
("Phase3_0197.R221_Bruecken_Lean_Kandidaten","Phase3_0197.R221SignedSplitP55Plane","PHASE_III/Phase3_0197/R221SignedSplitP55Plane.lean"),
("Phase3_0197.G768NonvacuityCandidates","Phase3_0197.G768NonvacuityWitnesses","PHASE_III/Phase3_0197/G768NonvacuityWitnesses.lean"),
("Phase3_0174.GenesisHaarRelaxationTest","Phase3_0174.GenesisHaarNonRelaxation","PHASE_III/Phase3_0174/GenesisHaarNonRelaxation.lean"),
("Phase3_0180.GenesisPrimitivePhaseProbeFixed","Phase3_0180.GenesisPrimitivePhasePartnerReadout","PHASE_III/Phase3_0180/GenesisPrimitivePhasePartnerReadout.lean"),
("LocalStar.EnergyTests","LocalStar.DeltaEnergyWitnesses","LocalStars/Response/LocalStar/DeltaEnergyWitnesses.lean"),
("LocalStar.TreeTests","LocalStar.FiniteTreeCertificatesAndExamples","LocalStars/Response/LocalStar/FiniteTreeCertificatesAndExamples.lean"),
("LocalStar.GroundedTests","LocalStar.GroundedResponseIdentities","Interdisciplinary/B10_B14/LocalStar/GroundedResponseIdentities.lean"),
("LocalStar.WiredTests","LocalStar.WiredResistanceIdentities","Interdisciplinary/B10_B14/LocalStar/WiredResistanceIdentities.lean"),
("LocalStar.ResponseLorentzB13SelectionTest","LocalStar.ResponseLorentzB13UnitFormRejection","LocalStars/Algebra/LocalStar/ResponseLorentzB13UnitFormRejection.lean"),
("Rootless_F0_A0.RootlessPrototype","Rootless_F0_A0.FiniteSubgraphSchurRealization","Interfaces/FiniteResponse/Rootless_F0_A0/FiniteSubgraphSchurRealization.lean")]
lake=Path("lakefile.toml").read_text()
export=Path("tools/export/ExportDeps_All.lean").read_text()
for oldname,newname,src in pairs:
    require(Path(src).is_file() and newname in mq and sha(Path(src))==mq[newname]["source_sha256"] and oldname not in mq,"current module binding "+newname)
    require("import "+newname in export and "import "+oldname not in export,"export name "+newname)
    print("CNNA_TRIAGE_RENAME",oldname,newname,sha(Path(src)),flush=True)
r221=Path(pairs[0][2])
require(sha(r221)=="2c3023e1f384d41ea0d92219cf2b9ded2f258d8f3d4946e67b4d6994e3fed951","R221 original source mismatch")
baseinfo=json.loads(Path("knowledge/BASELINE.json").read_text())
ep=Path("knowledge/host0206/environment.tsv.gz")
require(sha(ep)==baseinfo["host_exports"][ep.name]["sha256_gzip"],"historical export hash")
with gzip.open(ep,"rt",encoding="utf-8") as f:
    rr=[l.rstrip("\n") for l in f if l.startswith("C\t") and "\tPhase3_0197.R221SignedSplitP55Plane\t" in l]
r221names=re.findall(r"^#print axioms (\S+)",r221.read_text(),re.M)
require(len(r221names)==9 and set(r221names)<={l.split("\t")[1] for l in rr},"R221 historic endpoint binding")
for a in rr:
    if a.split("\t")[1] in r221names:
        print("CNNA_TRIAGE_R221_EXPORT",a.split("\t")[:8],flush=True)
audit1=Path("Verification/Audit/LocalStarAudit/ExpectedModules.lean")
audit2=Path("Verification/Audit/ResearchAudit/FailClosed.lean")
for oldname,newname,src in pairs[4:]:
    require(oldname not in audit1.read_text() and oldname not in audit2.read_text(),"stale audit literal "+oldname)
    require(newname in audit1.read_text() or newname in audit2.read_text(),"missing replacement audit literal "+newname)
core=Path("LocalStars/Core/LocalStar.lean").read_text()
for oldname,newname,src in pairs[4:8]:
    require("namespace "+newname in Path(src).read_text() and oldname not in core and newname in core,"namespace/doc mismatch "+newname)
# The removed full-release registry and private declaration migration maps cannot be independently checked from slim main.
triage={
"CL-01":"Original UR12 lines 9-42 recovered. Current renamed R221 source exact original SHA-256 2c3023e1..., all nine #print axioms endpoint names found in SHA-bound HOST_0206 export; four abstract SignedResponseIso lemmas and five P55 plane endpoints, not six open bridges. Current module_queue still LEXICAL_SCAN_ONLY/UNRESOLVED with zero anchors; reconcile module metadata/endpoint binding and preserve historical Phase II status. Old full registry supersession fields unavailable in slim tree. Partial, not a mathematical defect.",
"CL-02":"Original UR12 lines 46-100 recovered. All four RENAME_0201R final module names now exist, old module IDs absent from module_queue, current hashes and exporter imports checked. Historical registry ZIP, exact old-to-new mapping and release manifests not present in slim distribution; do not claim independent validation of removed historical files. Current rename implemented; retain partial until mapping/documentation disposition confirmed.",
"CL-04":"Original UR12 lines 123-155 recovered. All six 3.0203 proposed content names present and source-bound, old IDs absent, exporter imports updated. Historical slim replay EXPORT_IDENTITY.txt reports successful native build, audits and lake check after renames, not a new independent full replay. Full historical migration manifest and original registry rebind not available; partial pending archival mapping disposition.",
"CL-07":"Original UR12 lines 185-200: six stale audit module literals fixed historically. Current ExpectedModules.lean and ResearchAudit/FailClosed.lean contain new names and no corresponding old literals; current sources and exporter registered. Native slim replay EXPORT_IDENTITY.txt reports audit success and kernel acceptance. No fresh full audit run; old 26-binding migration validator archived. Current audit-literal remediation evidenced, historical release not revalidated.",
"CL-08":"Original UR12 lines 204-227 explicitly records Antaris decision option (a), superseding keep-names proposal. Four current namespaces match renamed modules; core imports/documentation use new names. Historical complete old-to-new declaration map including private names, regenerated old registry, lakefile header and global migration identity not independently established. Keep partial; no mass rename or build needed without owner authorization.",
"CL-17":"Original UR12 lines 311-315 reports native merge in 3.0206r but no Claude revalidation. Current BASELINE binds HOST_0206 environment, decl_meta and premises exports; historical slim replay reports 70154 constants, identical row multiset, and current Katalog CI verifies baseline plus additive migrations. Original REGISTRATION_DELTA.tsv and frozen release registry absent in slim distribution, CL-10 and release validators separate. Partial pending verification of original merge or explicit archival supersession."
}
for cl,note in triage.items():
    if cl=="CL-07":
        commands.append(change_args("chatgpt",cl,"resolved_pending_review",resolution_revision=sha(audit1),note=note+" Resolution digest binds current ExpectedModules.lean; second audit source SHA-256 "+sha(audit2)+". Claude to countercheck."))
    else:
        commands.append(change_args("chatgpt",cl,"partial",note=note))
for c in commands: check_review_args(*c)
for c in commands: run_review(*c)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
