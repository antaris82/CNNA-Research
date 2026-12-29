from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
from verify import here,table,require,main,check_names

parser=argparse.ArgumentParser(description="Review replay, Lean 4.35.0")
parser.add_argument("root",nargs="?",type=Path,default=here.parents[2])
parser.add_argument("--scope",choices=["all","author","pending","proof","comparison","joined"],default="all")
parser.add_argument("--existing",action="store_true",help="use existing, trusted .oleans in this checkout")
parser.add_argument("--joined-file",type=Path,help="external Joined.lean from Claude at 489dd5a4, used exclusively by --scope joined")
args=parser.parse_args()
require((args.scope=="joined")==bool(args.joined_file),"--scope joined requires --joined-file and vice versa")
if args.joined_file:
    external=args.joined_file.read_bytes()
    require(hashlib.sha256(external).hexdigest()=="586c5e05c701d82765f4fe6b589c505bae4826a0de66f01ddf7ee80dc6120e70","Unexpected Joined.lean digest")
root=args.root.resolve()
profiles=main(root)
env=dict(os.environ)
env.pop('LEAN_PATH',None)
env.setdefault('LEAN_NUM_THREADS','1')
def run(cmd,cwd=root,output=False):
    print("+"," ".join(str(x) for x in cmd),flush=True)
    if output:
        out=subprocess.check_output(cmd,cwd=cwd,env=env,text=True)
        print(out,flush=True)
        return out
    subprocess.run(cmd,cwd=cwd,env=env,check=True)
require("version 4.35.0" in run(["lean","--version"],output=True),"wrong toolchain")
if args.scope=="comparison":
    require(not args.existing,"comparison runs its own Lake targets")
    project=root/'CONTINUUM_RESEARCH/MATHLIB_BRIDGE'
    modules=sorted({x["module"] for x in table("comparison.tsv")})
    run(["lake","build",*["+"+m+":olean" for m in modules]],project)
    print("Comparison module build completed. The native axiom policy is separate.")
    sys.exit(0)

rows=table("audit/results.tsv")
if args.scope=="author":
    rows=[r for r in rows if r["local_check"]=="replayed"]
elif args.scope=="pending":
    rows=[r for r in rows if r["local_check"]!="replayed"]
elif args.scope in {"proof","joined"}:
    rows=[]
modules=sorted({r["module"] for r in rows})
supplements=args.scope in {"all","proof","author"}
proof_imports=["Rootless_Global.G312FirstHitSupremum","Phase3_0212.CL101Spectral"]
targets=sorted(set(modules+(proof_imports if supplements else [])))
if args.scope=="joined":
    targets=proof_imports+["Phase3_0222.CL220RegionalLogic"]
if not args.existing:
    run(["lake","build",*["+"+m+":olean" for m in targets]])
with tempfile.TemporaryDirectory(prefix="paper-bc-") as work:
    tmp=Path(work)
    lib=root/'.lake/build/lib/lean'
    roots=[str(tmp),str(lib)]
    if args.existing:
        for record in table("audit/dependencies.tsv"):
            rel=Path(*record["module"].split(".")).with_suffix(".olean")
            entry=lib/rel
            if entry.is_symlink() and entry.is_file():
                dest=entry.resolve()
                base=dest.parents[len(rel.parts)-1]
                require(base/rel==dest,"Unexpected .olean symlink layout")
                if str(base) not in roots:
                    roots.append(str(base))
    env["LEAN_PATH"]=os.pathsep.join(roots)
    def test(mm,names,native=True):
        src=tmp/'Query.lean'
        src.write_text("".join(f"import {m}\n" for m in mm)
                       +"".join(f"#check {n}\n#print axioms {n}\n" for n in names))
        kernel=run(["leanchecker","--verbose",*mm],output=True)
        for m in mm:
            require("replaying "+m+"\n" in kernel,"missing replay "+m)
        result=run(["lean","-DwarningAsError=true",str(src)],output=True)
        found=check_names(result,names)
        for name,ax in found.items():
            if name in profiles:
                require(profiles[name]==ax,"Axiom mismatch "+name)
    if args.scope=="joined":
        src=tmp/"Joined.lean"
        src.write_bytes(external)
        run(["lean","-DwarningAsError=true","-R",str(here/"proof"),"-o",str(tmp/"FirstHitTransfer.olean"),
             str(here/"proof"/"FirstHitTransfer.lean")])
        run(["lean","-DwarningAsError=true","-R",str(tmp),"-o",str(tmp/"Joined.olean"),str(src)])
        profiles["ClaudeCheck.transfer_all"]={"propext","Quot.sound"}
        test(["FirstHitTransfer","Joined"],["ClaudeCheck.transfer_all"])
        print("External Joined.lean replayed. A human review is separate.")
        sys.exit(0)
    for i in range(0,len(modules),3):
        group=modules[i:i+3]
        test(group,[r["name"] for r in rows if r["module"] in group])
    if supplements:
        proofs=["FirstHitTransfer","ShellCounts"]
        for m in proofs:
            run(["lean","-DwarningAsError=true","-R",str(here/"proof"),"-o",str(tmp/(m+".olean")),
                 str(here/"proof"/(m+".lean"))])
        test(proofs,["PaperB.gap_split","PaperB.transfer","PaperB.regional","PaperC.sorted_counts"])
print("Successful replay",args.scope,len(modules),"project modules",len(rows),"project declarations","supplements",supplements)
