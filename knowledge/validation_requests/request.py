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
for c in commands: check_review_args(*c)
for c in commands: run_review(*c)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
