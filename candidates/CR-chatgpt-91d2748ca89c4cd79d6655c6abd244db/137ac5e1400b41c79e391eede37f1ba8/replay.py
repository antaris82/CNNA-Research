"""Isolated Lean replay. Supply a clean checkout at the pinned base, then a fresh output directory."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

BASE = "a7b4124c5a836e700aaaacc5b0092aacd5e283e2"
MODULES = ['OverlapRigidity', 'InvariantPlanes', 'NormBarrier', 'FiniteTurns', 'StrongTurns', 'RayTurn', 'RayConvergence', 'OutsideBank', 'BankDefect', 'QuarterTest', 'MarkCoupling', 'CoherentTurns', 'MirrorScale', 'MirrorWord', 'MirrorEstimate', 'TurnMirrors', 'IsometricTurns', 'TurnPackets', 'PortSpan', 'ResponseTurns', 'SkewBarrier', 'TurnDomain', 'CircularDomain']
PROBE = r"""open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if (@@MODULES@@ : List String).contains m.toString then
        let axs ← Lean.collectAxioms n
        if axs.any (fun a => a != `propext && a != `Quot.sound) then
          throwError "disallowed axiom at {n}: {axs.toList}"
        let th := match ci with
          | .thmInfo _ => true
          | _ => false
        out := out.push s!"{m}\t{n}\t{n.isInternal}\t{th}\t{axs.toList}"
  if out.isEmpty then throwError "no constants"
  for l in out.qsort (· < ·) do IO.println l
"""
src = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True,exist_ok=False)
env = dict(os.environ,LEAN_NUM_THREADS="3")
env.pop("LEAN_PATH",None)

def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)

def log(s):
    with (out/"build.log").open("a") as f:
        print(s,file=f)
    print(s,flush=True)

def run(*args, cwd=repo, stdin=None):
    r = sp.run(args,cwd=cwd,env=env,input=stdin,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
    log(" ".join(args)+" exit="+str(r.returncode))
    require(r.returncode==0,r.stdout[-5000:])
    return r.stdout

require(run("git","rev-parse","HEAD").strip()==BASE,"wrong base")
log("Base "+BASE)
require(not run("git","status","--porcelain").strip(),"unclean checkout")
version=run("lean","--version").strip()
log(version)
require("version 4.35.0," in version,version)
with tempfile.TemporaryDirectory() as td:
    dest=Path(td)
    mods=[]
    imports=set()
    files=[]
    for row in (src/"support.tsv").read_text().splitlines():
        path,digest=row.split("\t")
        f=repo/path
        require(hashlib.sha256(f.read_bytes()).hexdigest()==digest,path)
        files.append(f)
    files.extend(src/(m+".lean") for m in MODULES)
    require(set(MODULES)=={f.stem for f in src.glob("*.lean")},"unexpected sources")
    for f in files:
        require(f.stem not in mods,f.name)
        mods.append(f.stem)
        data=f.read_bytes()
        (dest/f.name).write_bytes(data)
        code=data.decode()
        require(not re.search(r"\b(?:Nat|Int|Rat|Fin|sorry|admit|axiom|native_decide|unsafe|classical)\b",code),f.name)
        imports.update(re.findall(r"^import ([\w.]+)$",code,re.M))
        log(hashlib.sha256(data).hexdigest()+" "+f.name)
    build=run("lake","build",*["+"+m+":olean" for m in sorted(imports-set(mods))])
    log(build.strip().splitlines()[-1])
    env["LEAN_PATH"]=str(dest)+os.pathsep+run("lake","env","printenv","LEAN_PATH").strip()
    for m in mods:
        r=run("lean","-j1","-DwarningAsError=true","-o",m+".olean",m+".lean",cwd=dest)
        probes=re.findall(r"^#print axioms ([A-Za-z0-9_'.]+)$",(dest/(m+".lean")).read_text(),re.M)
        reports=r.strip().splitlines()
        require(len(probes)==len(reports),r[:900])
        for name,line in zip(probes,reports):
            probe_result=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
            require(probe_result and (probe_result[1]==name or probe_result[1].endswith("."+name)),line)
            require(set((probe_result[2] or "").split(", ")) <= {"","propext","Quot.sound"},line)
            log(line)
        log(run("leanchecker","-v",m,cwd=dest).strip())
    head="".join("import "+m+"\n" for m in mods)
    probe=PROBE.replace("@@MODULES@@",json.dumps(mods))
    outrows=run("lean","-j1","-DwarningAsError=true","--stdin",cwd=dest,stdin=head+"import Lean\n"+probe)
    rows=[line.split("\t") for line in outrows.splitlines()]
    require({r[0] for r in rows}==set(mods),"incomplete census")
    require(all(len(r)==5 for r in rows),"invalid census")
    names=[n for m,n,internal,th,_ in rows if m in MODULES and internal=="false" and th=="true"
           and not n.startswith("_private.") and "._" not in n and ".match_" not in n and ".eq_" not in n]
    require(names,"no public endpoints")
    ax=run("lean","-j1","-DwarningAsError=true","--stdin",cwd=dest,
           stdin=head+"".join("#print axioms "+n+"\n" for n in names))
    hits=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",ax)
    require([n for n,_ in hits]==names,"endpoint count mismatch")
    (out/"axioms.log").write_text(ax)
    for m in mods:
        log(m+" declarations "+str(sum(r[0]==m for r in rows)))
    log("Checked "+str(len(rows))+" constants including support. Allowed axioms propext and Quot.sound.")
    log(str(len(names))+" public theorem checks in candidate modules. Isolated replay PASS.")
