from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
s=Path("Traces.lean").read_text()
with TemporaryDirectory(dir=".") as d:
    for old,new in [
        ("x Mark.both = Z p","x onlyA = Z p"),
        ("wt p (orbit p k d x n (flag a)) = historySum","wt p (orbit p k d x n idle) = historySum"),
        ("(test p true) = 𝟙 ∧","(test p true) = 𝟘 ∧")]:
        assert s.count(old)==1,old
        path=Path(d)/"Mutation.lean"
        path.write_text(s.replace(old,new))
        r=subprocess.run(["lean",str(path)],capture_output=True,text=True)
        assert r.returncode and "error" in r.stdout and any(w in r.stdout for w in ("mismatch","unsolved goals","rewrite","failed to unify")),r.stdout[:500]
        print(old,"rejected",r.stdout.splitlines()[0])
