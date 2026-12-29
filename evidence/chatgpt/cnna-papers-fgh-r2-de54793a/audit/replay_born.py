"""Run only the diagnostic H22-H24 alias route in a temporary directory."""
import os, re, subprocess, tempfile
from pathlib import Path
from verify import root, audit, rows, verify, digest

def run(args, cwd, env):
    print("+", *args, flush=True)
    p = subprocess.run(args,cwd=cwd,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(p.stdout,flush=True)
    print("exit",p.returncode,flush=True)
    p.check_returncode()
    return p.stdout

verify()
env = dict(os.environ, LEAN_NUM_THREADS="1")
env.pop("LEAN_PATH",None)
assert "4.35.0" in run(["lean","--version"],root,env)
route = rows(audit / "born-route.tsv")
anchors = rows(audit / "anchors.tsv")
native = ["+"+x["imports"]+":olean" for x in route if x["role"]=="alias"]
run(["lake","-KwarningAsError=true","build",*native],root,env)
lib = root / ".lake/build/lib/lean"
for x in route:
    if x["role"]=="alias":
        assert (lib / x["imports"].replace(".","/")).with_suffix(".olean").is_file()
with tempfile.TemporaryDirectory(prefix="fgh-r2-") as tmp:
    work = Path(tmp)
    (work / "lean-toolchain").write_bytes((root / "lean-toolchain").read_bytes())
    env["LEAN_PATH"] = os.pathsep.join([tmp,str(lib)])
    count=0
    for row in route:
        k=row["module"]
        data=("import "+row["imports"]+"\n").encode() if row["role"]=="alias" else (root / row["path"]).read_bytes()
        assert digest(data)==row["sha256"]
        (work / (k+".lean")).write_bytes(data)
        run(["lean","-j1","-DwarningAsError=true",k+".lean","-o",k+".olean"],work,env)
        if row["role"]!="target":
            continue
        out=run(["leanchecker","--verbose",k],work,env)
        assert re.search(r"replaying "+re.escape(k)+r"(?:\s|$)",out)
        names=[v["fqn"] for v in anchors if v["module"]==k]
        assert len(names)=={"BornThreshold":1,"BornCriterion":4,"NeighborBalance":5}[k]
        (work / "CheckOne.lean").write_text("import "+k+"\n"+"".join("#check "+n+"\n#print axioms "+n+"\n" for n in names))
        out=run(["lean","-j1","-DwarningAsError=true","CheckOne.lean"],work,env)
        for n in names:
            assert re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[(?:(?:propext|Quot.sound)[, ]*)+\])",out), n
            count+=1
    assert count==10
    print("Diagnostic route only. Three replays and ten axiom probes passed.")
