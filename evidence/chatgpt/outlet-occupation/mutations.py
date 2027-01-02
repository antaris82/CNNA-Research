from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
with TemporaryDirectory(dir=".") as d:
    for module,old,new in [
        ("CountCheck","mouth p i (countStep p k d x (c + one))","mouth p i (countStep p k d x c)"),
        ("CountCheck","∀ c, c ≠ zer → c ≠ one → counted","∀ c, c ≠ zer → c ≠ zer → counted"),
        ("Occupation","mass p a x + historySum (signal","mass p a x + -historySum (signal"),
        ("Occupation","TreeZ.oneZ + TreeZ.oneZ","TreeZ.oneZ + TreeZ.zeroZ"),
        ("Occupation","= -reserve p a x ∧","= reserve p a x ∧")]:
        s=Path(module+".lean").read_text()
        assert s.count(old)==1,old
        path=Path(d)/"Mutation.lean"
        path.write_text(s.replace(old,new))
        r=subprocess.run(["lean",str(path)],capture_output=True,text=True)
        assert r.returncode and "error" in r.stdout and any(w in r.stdout for w in ("mismatch","unsolved goals","rewrite","failed to unify","is false","not definitionally equal","proved that the proposition")),r.stdout[:500]
        print(old,"rejected",r.stdout.splitlines()[0],flush=True)
