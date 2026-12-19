from pathlib import Path
import csv, hashlib, os, re, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", str(here), "rev-parse", "--show-toplevel"], text=True).strip())
os.chdir(repo)
support = []
with (here/"support.tsv").open() as stream:
    for row in csv.DictReader(stream, delimiter="\t"):
        path = repo/row["source"]
        assert hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"], path
        support.append(path)
modules = [
    "NativeFirstPlane",
    "NativeStarReturn",
    "NativeCompoundFrame",
    "NativeCompoundClosure",
    "NativeCompoundCouplings",
    "NativeCompoundMatrix",
    "NativeCompoundCoordinates",
    "NativeCompoundGram",
    "NativeCompoundDeterminant",
    "NativeCompoundEndpoint",
]
targets = [
    "+Phase3_0201.FoilR249CrossingRange", "+Phase3_0154.ExteriorPackets",
    "+Phase3_0050.EdgeProfiles", "+RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport",
    "+LocalStar.PolyIdentity", "+TreeAnalysis.OrderedField",
    "+Phase3_0212.SiblingDarkGram", "+Phase3_0212.C103Frame",
]

def run(cmd, env=None, capture=False):
    print("$", subprocess.list2cmdline([str(x) for x in cmd]), flush=True)
    return subprocess.run(cmd, check=True, env=env, text=True, stdout=subprocess.PIPE if capture else None)

run(["lean","--version"])
run(["lake","build",*targets])
deps=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],text=True).strip()
with tempfile.TemporaryDirectory(prefix="cnna-cl218-native-") as directory:
    tmp=Path(directory)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(tmp),deps]))
    all_sources=support+[here/(m+".lean") for m in modules]
    for f in all_sources:
        run(["lean","-j1","-o",str(tmp/(f.stem+".olean")),str(f)],env)
    for m in modules:
        run(["leanchecker","-v",m],env)
    declarations=[]
    for f in all_sources[len(support):]:
        body=f.read_text()
        ns=re.search(r"^namespace (\S+)",body,re.M).group(1)
        declarations.extend(ns+"."+x for x in re.findall(r"^(?:theorem|def|structure|inductive|abbrev) ([^\s(:]+)",body,re.M))
        assert not re.search(r"\b(?:sorry|admit|Classical|native_decide|axiom)\b|^import Lean",body,re.M),f
    probe=tmp/"AxiomProbe.lean"
    probe.write_text("".join(f"import {m}\n" for m in modules)+"".join(f"#print axioms {n}\n" for n in declarations))
    axioms=run(["lean","-j1",str(probe)],env,capture=True).stdout
    print(axioms,end="")
    assert len(axioms.splitlines()) == len(declarations)
    for line in axioms.splitlines():
        if "does not depend on any axioms" in line:
            continue
        match=re.search(r"depends on axioms: \[(.*)\]$",line)
        assert match and set(match.group(1).split(", ")) <= {"propext","Quot.sound"},line
    print(f"PUBLIC_AXIOM_PROBE_PASS {len(declarations)}",flush=True)
run([sys.executable,str(here/"controls.py")])
