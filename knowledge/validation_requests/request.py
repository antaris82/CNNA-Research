"""Independent native kernel review CL-109 and trace companion; no events."""
from pathlib import Path
import collections, hashlib, json, os, re, sqlite3, subprocess, tempfile
import task_workflow

ROOT=Path.cwd()
BASE="3ed5c56023c49e1063b9b8dbf8ae3d3c01a871a8"
items=json.loads("[[\"CL-109\",\"fb38b75102774816984d44a31b4065e0\",\"347fc87e43194041a805210ea4e1889bcebd7366d1513d3f9b1d0e9cc73a257b\",\"dfcedc22027b4c61899018bb575d6c71\",[[\"C109Feeder.lean\",21],[\"C109Trace.lean\",19],[\"C109Clock.lean\",46],[\"C109Main.lean\",15]],63],[\"CR-claude-1aefefb3faf9470d98c9dcfe1e20cd46\",\"259bfd05aa5749bda1d58a7354f2d944\",\"3d487eff3560d67cd88e1b3f1338bfd25b7dda610eec6a72affd51b033dff325\",\"ef059312277844d3a656f6e2ab740fdc\",[[\"CR1aefTrace.lean\",29]],29]]")
def require(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def run(*a,**kw):
    return subprocess.run(a,cwd=ROOT,check=True,**kw)
require(subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==BASE,"wrong base")
with sqlite3.connect(ROOT/"knowledge/RESEARCH.sqlite") as db:
    db.row_factory=sqlite3.Row
    for cid,claim,digest,prev,files,nlog in items:
        row=dict(db.execute("SELECT * FROM _review_changes WHERE id=?",(cid,)).fetchone())
        require(row["author"]=="claude" and row["status"]=="candidate_ready" and row["latest"]==prev and row["baseline_matches"]==1 and row["candidate_digest"]==digest,"wrong candidate or stale revision")
        require(row["candidate_dir"]==f"candidates/{cid}/{claim}","wrong candidate directory")
        actual,build=task_workflow.validate_candidate(ROOT,row,row["candidate_dir"],digest,ready=True)
        require(actual==digest and build=="isolated_pass","manifest failure")
        print("CNNA_MANIFEST_OK",cid,digest,flush=True)
pattern=r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$"
def parse(output,allowed_modules):
    rows={}
    for raw,ax in re.findall(pattern,output,re.M):
        private=raw.startswith("_private.")
        name=raw
        if private:
            m=re.fullmatch(r"_private\.([^.]+)\.\d+\.(LocalStar\.Rootless\..+)",raw)
            require(m is not None and m[1] in allowed_modules,"unexpected private name "+raw)
            name=m[2]
        require(name.startswith("LocalStar.Rootless.") and name not in rows,"unexpected or duplicate endpoint "+raw)
        rows[name]=(private,tuple(sorted(v.strip() for v in ax.split(",") if v.strip())))
    return rows

with tempfile.TemporaryDirectory(prefix="cnna-cl109-") as directory:
    tmp=Path(directory)
    tar=tmp/"elan.tar.gz"
    run("curl","--fail","--location","--silent","--show-error","--retry","3","--output",str(tar),"https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz")
    require(sha(tar)=="797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4","Elan asset digest mismatch")
    run("tar","-xzf",str(tar),"-C",str(tmp))
    env=dict(os.environ,ELAN_HOME=str(tmp/"elan"))
    env["PATH"]=str(tmp/"elan"/"bin")+os.pathsep+env["PATH"]
    run(str(tmp/"elan-init"),"-y","--default-toolchain","none","--no-modify-path",env=env)
    toolchain=(ROOT/"lean-toolchain").read_text().strip()
    require(toolchain=="leanprover/lean4:v4.35.0","toolchain drift")
    run("elan","toolchain","install",toolchain,env=env)
    version=subprocess.check_output(["lean","--version"],env=env,text=True)
    require("4.35.0" in version and "eb6cafb" in version,"unexpected compiler")
    print(version,flush=True)
    run("lake","build","+Phase3_0201.FoilProtectedFeeder","+Phase3_0201.FoilProtectedOverlap","+Phase3_0200.FoilNativeFlow","+Phase3_0137.TwoNonSquare",env=env)
    lp=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],env=env,text=True).strip()
    paths=[str((ROOT/x).resolve()) for x in lp.split(os.pathsep) if x]
    for cid,claim,digest,prev,files,nlog in items:
        folder=ROOT/"candidates"/cid/claim
        work=tmp/cid
        work.mkdir()
        penv=dict(env,LEAN_PATH=os.pathsep.join([str(work),*paths]))
        rows={}
        for f,count in files:
            source=(folder/f).read_text()
            names=re.findall(r"^(private )?(?:noncomputable )?(?:theorem|def|abbrev|lemma|structure) ([A-Za-z0-9_']+)",source,re.M)
            expected={"LocalStar.Rootless."+name:bool(private) for private,name in names}
            require(len(names)==len(expected)==count,"declaration count mismatch "+f)
            probe=work/f
            probe.write_text(source+"\n"+"\n".join("#print axioms "+name for name in expected)+"\n")
            proc=subprocess.run(["lean","--root="+str(work),"-o",str(probe.with_suffix(".olean")),str(probe)],cwd=ROOT,env=penv,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            print(proc.stdout,flush=True)
            require(proc.returncode==0,"Lean rejected "+f)
            require(not re.search(r"declaration uses.*sorry|sorryAx|^.*?\b(?:error|warning):",proc.stdout,re.I|re.M),"unexpected Lean diagnostics")
            actual=parse(proc.stdout,{Path(f).stem})
            require({name:private for name,(private,ax) in actual.items()}==expected,"endpoint/private mismatch "+f)
            require(all(set(ax)<={"propext","Quot.sound"} for private,ax in actual.values()),"forbidden axiom")
            require(not (rows.keys()&actual.keys()),"duplicate across candidate modules")
            rows.update(actual)
        logged=parse((folder/"axioms.log").read_text(),{"_stdin",*{Path(f).stem for f,count in files}})
        require(len(logged)==nlog and all(rows.get(name)==ax for name,ax in logged.items()),"author log mismatch")
        require(len(rows)==sum(count for f,count in files),"wrong total")
        print("CNNA_KERNEL_PASS",cid,digest,len(rows),"author logged",nlog,dict(collections.Counter(",".join(ax) for private,ax in rows.values())),flush=True)
