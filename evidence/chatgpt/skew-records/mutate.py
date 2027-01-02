from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
s=Path("Wave.lean").read_text()
with TemporaryDirectory(dir=".") as d:
    for old,new in [
        ("val p (true,line) (s o) z = (turn r).2","val p (true,line) (s o) z = 𝟘"),
        ("cut p a (device p k d x) = device","cut p (!a) (device p k d x) = device"),
        ("retract p false (retract p true x)","retract p false x")]:
        assert s.count(old)==1
        path=Path(d)/"Mutation.lean"
        path.write_text(s.replace(old,new))
        r=subprocess.run(["lean",str(path)],capture_output=True,text=True)
        assert r.returncode and "error" in r.stdout and any(w in r.stdout for w in ("mismatch","unsolved goals","rewrite","failed to unify")),r.stdout[:500]
        print(old,"rejected",r.stdout.splitlines()[0])
