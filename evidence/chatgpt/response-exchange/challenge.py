from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
with TemporaryDirectory(dir=".") as d:
    for module,old,new in [
        ("GapCheck","= sq (turn k).1 * sq (turn k).2 := by","= 𝟘 := by"),
        ("GapCheck","level 𝟘 = -omegaRealTwo := by","level 𝟘 = omegaRealTwo := by"),
        ("Resonant","four * four = seven + nine","four * four = seven + nine + 𝟙"),
        ("Resonant","matter p (next p a b (next p a b (x,x))) =","light p (next p a b (next p a b (x,x))) ="),
        ("Fresh","val p V (s j) (tapAt p t x) = val p V j x","val p V (s j) (tapAt p t x) = 𝟘"),
        ("Fresh","val p V o z.2 ≠ 𝟘 := by","val p V (s (s o)) z.2 ≠ 𝟘 := by")]:
        s=Path(module+".lean").read_text()
        assert s.count(old)==1,old
        path=Path(d)/"Mutation.lean"
        changed=s.replace(old,new)
        stop=changed.find("\ntheorem ",changed.index(new,s.index(old))+len(new))
        path.write_text(changed if stop<0 else changed[:stop])
        r=subprocess.run(["lean",str(path)],capture_output=True,text=True)
        assert r.returncode and "error" in r.stdout and any(w in r.stdout for w in ("mismatch","unsolved goals","rewrite","failed to unify","not definitionally equal","failed to unfold","Tactic `rfl` failed")),r.stdout[:500]
        print(old,"rejected",r.stdout.splitlines()[0],flush=True)
