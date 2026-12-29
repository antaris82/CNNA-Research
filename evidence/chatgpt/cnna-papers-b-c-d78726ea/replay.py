from pathlib import Path
import argparse
import os
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
from verify import here,table,require,main,check_names

parser=argparse.ArgumentParser(description="Review replay, Lean 4.35.0")
parser.add_argument("root",nargs="?",type=Path,default=here.parents[2])
parser.add_argument("--scope",choices=["all","author","pending","proof","comparison"],default="all")
parser.add_argument("--existing",action="store_true",help="use existing, trusted .oleans in this checkout")
args=parser.parse_args()
root=args.root.resolve()
main(root)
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
elif args.scope=="proof":
    rows=[]
modules=sorted({r["module"] for r in rows})
supplements=args.scope in {"all","proof","author"}
proof_imports=["Rootless_Global.G312FirstHitSupremum","Phase3_0212.CL101Spectral"]
targets=sorted(set(modules+(proof_imports if supplements else [])))
if not args.existing:
    run(["lake","build",*["+"+m+":olean" for m in targets]])
with tempfile.TemporaryDirectory(prefix="paper-bc-") as work:
    tmp=Path(work)
    env['LEAN_PATH']=str(tmp)+os.pathsep+str(root/'.lake/build/lib/lean')
    def test(mm,names,native=True):
        src=tmp/'Query.lean'
        src.write_text("".join(f"import {m}\n" for m in mm)
                       +"".join(f"#check {n}\n#print axioms {n}\n" for n in names))
        kernel=run(["leanchecker","--verbose",*mm],output=True)
        for m in mm:
            require("replaying "+m+"\n" in kernel,"missing replay "+m)
        result=run(["lean","-DwarningAsError=true",str(src)],output=True)
        check_names(result,names)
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
