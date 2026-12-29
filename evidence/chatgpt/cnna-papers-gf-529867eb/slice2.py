"""Isolated algebraic reproof of the very same GF2 statement. All other declarations retain their original bytes."""
from pathlib import Path
import hashlib,sys,os,subprocess as sp
assert __debug__
root=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
out.mkdir(exist_ok=True,parents=True)
os.environ.update(LEAN_PATH=str(out)+':'+os.environ['LEAN_PATH'],LEAN_NUM_THREADS="1",MIMALLOC_PURGE_DELAY='0',MIMALLOC_PURGE_DECOMMITS='1',MIMALLOC_ALLOW_LARGE_OS_PAGES='0')
assert '4.35.0' in sp.check_output(['lean','--version'],text=True)
p=out/'Phase3_0214';p.mkdir(exist_ok=True)
src=(root/'PHASE_III/Phase3_0214/CL111Comparison.lean').read_text()
i=src.index('  decide +kernel\n',src.index('theorem c111_ensemble_mismatch'))
proof=r'''  have twice (x : QStar) : x + x = x * twoQ := by
    rw [left_distrib,mul_one]
  have h4 : twoQ * twoQ = fourQ := (twice twoQ).symm
  have h8 : fourQ * twoQ = eightQ := (twice fourQ).symm
  have d1 : fourQ + -(𝟙 : QStar) = threeQ := by
    rw [← add_assoc twoQ 𝟙 𝟙,add_assoc threeQ 𝟙,add_neg_cancel,add_zero]
  have d2 : twoQ + -fourQ = -twoQ := by
    rw [neg_add,← add_assoc,add_neg_cancel,zero_add]
  have drift : c111DriftNumerator 𝟙 fourQ = -(threeQ * fourQ) := by
    unfold c111DriftNumerator
    rw [mul_one,d1,d2,mul_neg,mul_comm twoQ threeQ,mul_assoc,h4]
  refine ⟨add_comm twoQ fourQ,add_add_add_comm twoQ 𝟙 twoQ 𝟙,?_,?_⟩
  · unfold c111DriftNumerator
    rw [add_neg_cancel,mul_zero,zero_mul,mul_zero,zero_mul,zero_mul,add_zero]
  · have stretch : twoQ * eightQ = fourQ * fourQ := by
      rw [← h8,mul_left_comm twoQ fourQ twoQ,h4]
    rw [drift,← neg_add,neg_mul,twice,mul_assoc (threeQ * fourQ) twoQ eightQ,
        stretch,← mul_assoc (threeQ * fourQ) fourQ fourQ]
'''
s=src[:i]+proof+src[i+len('  decide +kernel\n'):]
assert s.replace(proof,'  decide +kernel\n')==src
f=p/'CL111Comparison.lean';f.write_text(s)
for d in os.environ['LEAN_PATH'].split(':')[1:]:
    q=Path(d)/'Phase3_0214/CL111Pulled.olean'
    if q.is_file():
        for v in q.parent.glob('CL111Pulled.*'):
            t=p/v.name
            if not t.exists():t.symlink_to(v.resolve())
        break
for args in [['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','Phase3_0214/CL111Comparison.olean','Phase3_0214/CL111Comparison.lean'],['leanchecker','--verbose','Phase3_0214.CL111Comparison']]:
    print('run',*args,flush=True)
    r=sp.run(args,cwd=out)
    print('exit',r.returncode,flush=True)
    if r.returncode:raise SystemExit(1)
