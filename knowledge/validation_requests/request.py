from pathlib import Path
import json, hashlib, sqlite3, re, subprocess, gzip
from validate_review import change_args, run_review, check_review_args, git, require
base="34fa4e38a68bf1511418566902950771fb67ce05"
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
commands=[]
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
    require(any(l.strip().rstrip(",")=="`"+newname for l in export.splitlines()) and not any(l.strip().rstrip(",")=="`"+oldname for l in export.splitlines()),"export module array "+newname)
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
"CL-02":"Original UR12 lines 46-100 recovered. All four RENAME_0201R final module names now exist, old module IDs absent from module_queue, current hashes and exporter module array checked. Historical registry ZIP, exact old-to-new mapping and release manifests not present in slim distribution; do not claim independent validation of removed historical files. Current rename implemented; retain partial until mapping/documentation disposition confirmed.",
"CL-04":"Original UR12 lines 123-155 recovered. All six 3.0203 proposed content names present and source-bound, old IDs absent, exporter module array updated. Historical slim replay EXPORT_IDENTITY.txt reports successful native build, audits and lake check after renames, not a new independent full replay. Full historical migration manifest and original registry rebind not available; partial pending archival mapping disposition.",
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
