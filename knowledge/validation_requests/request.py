from pathlib import Path
import json, hashlib, sqlite3, re, subprocess
from validate_review import change_args, run_review, check_review_args, git, require
base="fc5e98ac69f4f62e6775f75903b896c9c310e9f2"
targets=[["CL-104","2eb3307c1aff44d09e56ac830512d75d","0011","bf362fa627e940b3b569bfff6f2f3321",130,233,1104,132,["CL104TwoTick","CL104Outlet"]],["CL-50","4129f7b82d7d404689edf81e38f8d82c","0012","d185203d1c45497199688daa5492fd53",17,86,1078,18,["HoldingShell"]]]
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
require(git("rev-parse","HEAD")==base,"base drift")
with sqlite3.connect("knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    states={r["id"]:dict(r) for r in db.execute("SELECT * FROM _review_changes")}
    ids=("CL-01","CL-02","CL-04","CL-07","CL-08","CL-17")
    for r in db.execute("SELECT * FROM workflow_legacy_changes WHERE id IN (?,?,?,?,?,?) ORDER BY id",ids):
        print("CNNA_TRIAGE_LEGACY "+json.dumps(dict(r),ensure_ascii=False),flush=True)
    for r in db.execute("SELECT * FROM module_queue WHERE module LIKE '%R221%' OR module LIKE '%Candidate%' OR module LIKE '%Draft%' OR module LIKE '%0206%' ORDER BY module"):
        print("CNNA_TRIAGE_MODULE "+json.dumps(dict(r),ensure_ascii=False),flush=True)
    for r in db.execute("SELECT id,topic,text,scope FROM records WHERE id IN ('P58','C2.27') OR topic LIKE '%R221%'"):
        print("CNNA_TRIAGE_RECORD "+json.dumps(dict(r),ensure_ascii=False),flush=True)
commands=[]
oldrows=[l for l in Path("knowledge/config_migrations/0010/environment.tsv").read_text().splitlines() if l.startswith("C\t") and l.split("\t")[3]=="Phase3_0137.BranchingResolution"]
allnames=set()
for cl,claim,n,latest,pub,count,jobs,newtargets,mods in targets:
    r=states[cl]
    require(r["status"]=="resolved_pending_review" and r["integrator"]=="claude" and r["claim_id"]==claim and r["latest"]==latest,"integration state drift "+cl)
    d=Path("knowledge/config_migrations")/n
    migration=json.loads(d.with_suffix(".json").read_text())
    require(all(sha(d/f)==h for f,h in migration["evidence"].items()),"migration evidence mismatch "+cl)
    run=json.loads((d/"RUN.json").read_text())
    host=run["source_commit"]
    require(host==migration["host_commit"]==migration["source_commit"] and all(run[k]==0 for k in ("build_exit","endpoint_exit","export_exit")),"host run binding "+cl)
    prep=json.loads((d/"PREPARATION.json").read_text())
    require(prep["source_commit"]==host and prep["worktree_clean"] is True,"host not clean")
    log=(d/"targeted_build.log").read_text()
    require(f"Build completed successfully ({jobs} jobs)." in log and log.rstrip().endswith("exit=0") and not re.search(r"^(warning|error):",log,re.M),"build evidence "+cl)
    probes=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",(d/"endpoint_probe.log").read_text(),re.M)
    require(len(probes)==pub and len({name for name,_ in probes})==pub and all({x.strip() for x in a.split(",") if x.strip()}<={"propext","Quot.sound"} for _,a in probes),"endpoint evidence "+cl)
    rows=[l for l in (d/"environment.tsv").read_text().splitlines() if l.startswith("C\t")]
    require(len(rows)==count+10 and sorted(l for l in rows if l.split("\t")[3]=="Phase3_0137.BranchingResolution")==sorted(oldrows),"old export changed "+cl)
    recpath=Path("knowledge/integrations")/(claim+".json")
    rec=json.loads(recpath.read_text())
    require(rec["change_id"]==cl and rec["candidate_sha256"]==r["candidate_digest"] and rec["source_commit"]==host and rec["build_status"]=="integrated_host_pass","receipt binding "+cl)
    require(sha(recpath)==r["resolution_revision"] and all(sha(Path(f))==h for f,h in rec["evidence"].items()),"receipt evidence mismatch "+cl)
    p=Path("candidates")/cl/claim
    require(sha(p/"MANIFEST.json")==r["candidate_digest"],"candidate digest mismatch "+cl)
    manifest=json.loads((p/"MANIFEST.json").read_text())
    require(all(sha(p/f)==h for f,h in manifest["files"].items()),"candidate file mismatch "+cl)
    integ=json.loads((recpath.with_suffix("")/"INTEGRATION.json").read_text())
    before=migration["before_commit"]
    paths=[]
    for mod in mods:
        source=Path("PHASE_III/Phase3_0212")/(mod+".lean")
        paths.append(str(source))
        require(sha(source)==integ["source_change"]["new_files"][str(source)] and subprocess.check_output(["git","show",host+":"+str(source)])==source.read_bytes(),"host/source mismatch "+mod)
        original=(p/(mod+".lean")).read_bytes()
        if mod=="CL104Outlet":
            require(original.count(b"import CL104TwoTick\n")==1,"candidate import drift")
            original=original.replace(b"import CL104TwoTick\n",b"import Phase3_0212.CL104TwoTick\n")
        lines=source.read_bytes().splitlines(keepends=True)
        comments=[l for l in lines if l.startswith(("-- "+cl+" (claim "+claim+"):").encode())]
        require(len(comments)==1 and b"".join(l for l in lines if l!=comments[0])==original,"nonverbatim source "+mod)
    diffs=subprocess.check_output(["git","diff","--name-only",before,host],text=True).splitlines()
    require(set(diffs)==set(paths+["lakefile.toml","tools/export/ExportDeps_All.lean"]),"unexpected host delta "+cl)
    for f in ("lakefile.toml","tools/export/ExportDeps_All.lean"):
        old=subprocess.check_output(["git","show",before+":"+f])
        new=subprocess.check_output(["git","show",host+":"+f])
        require(hashlib.sha256(old).hexdigest()==migration["old_hashes"][f] and hashlib.sha256(new).hexdigest()==migration["new_hashes"][f],"config hash mismatch")
        for mod in mods:
            full="Phase3_0212."+mod
            edits=[(',"'+full+'"').encode()] if f=="lakefile.toml" else [('import '+full+'\n').encode(),(',\n  `'+full).encode()]
            for edit in edits:
                require(new.count(edit)==1,"registration mismatch "+mod)
                new=new.replace(edit,b"")
        require(new==old,"nonadditive config "+cl)
    overlay=[l for l in (recpath.with_suffix("")/"environment_added.tsv").read_text().splitlines() if l.startswith("C\t")]
    require(len(overlay)==count and sorted(overlay)==sorted(l for l in rows if l.split("\t")[3]!="Phase3_0137.BranchingResolution"),"overlay mismatch "+cl)
    names={l.split("\t")[1] for l in overlay}
    require(len(names)==count and not names&allnames,"overlay collision")
    allnames|=names
    identity=json.loads((recpath.with_suffix("")/"revision_identity_report.json").read_text())
    require(len(identity["new_targets"])==newtargets and not any(identity[k] for k in ("removed_targets","revision_changed","release_status_changed")),"reported identity changes "+cl)
    print("CNNA_INTEGRATION_CHECK",cl,pub,count,sha(recpath),flush=True)
    commands.append(change_args("chatgpt",cl,"verified",resolution_revision=sha(recpath),note=f"Independent integration countercheck: {len(mods)} native modules equal exact accepted sealed source byte-for-byte after removal of one documented header comment per file"+(" and one necessary CL104Outlet intra-candidate import rename" if cl=="CL-104" else "")+f". Receipt and migration {n} evidence hashes, current source vs exact host commit, strictly additive lakefile and exporter registration verified. Actual host targeted build {jobs} jobs exit 0, {pub} public probes within propext/Quot.sound, {count} overlay rows match scoped export; ten previous BranchingResolution rows unchanged, no intra-batch collision. No new full build, full export, external peer review or physical claim; record/anchor curation remains separate. Claude to close exact receipt."))
for c in commands: check_review_args(*c)
for c in commands: run_review(*c)
run_review("conflicts","--assert-clear")
for line in git("ls-files","--others","--exclude-standard").splitlines():
    if line.startswith("knowledge/events/chatgpt/"):
        print("CNNA_PUBLISH_FILE "+json.dumps({"path":line,"content":Path(line).read_text()}),flush=True)
