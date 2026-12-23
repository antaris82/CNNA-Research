"""Reproduce the exact existing trajectory and a new permutation negative control.
Run from the pinned CNNA root. No Lean compilation or catalogue writes.
"""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from collections import Counter
import runpy, subprocess, sqlite3
base='b6a8dfbead8610ae59f6bf8e194a97273a8c11cb'
tree='549ec48fd30b27d9f8fb5824d1053bf6be0e6b34'
p=Path('knowledge/reports/PAPER_E/register_complexity/temporal/limits/prototype')
def git(*x):return subprocess.check_output(['git',*x])
assert git('rev-parse','HEAD').decode().strip()==base
assert git('rev-parse','HEAD^{tree}').decode().strip()==tree
sources=['Vergleich.md','Kalibrierung.md','LagFloor.lean','Contacts.lean','Calibration.lean','Readout.lean','check.py.txt','Latency.lean']
for name in sources:
 b=(p/name).read_bytes()
 assert b==git('show',base+':'+(p/name).as_posix())
 print('SOURCE',sha256(b).hexdigest(),(p/name).as_posix())
c=sqlite3.connect('file:knowledge/RESEARCH.sqlite?mode=ro',uri=True)
terms=['1204.1712','Guerreiro','2001.02424','1.5121412','1906.02258','Gerrits','ab4533','photonics12060534','23398-z','Ziarkash']
for tab in ['bibliography','literature_links','literature_evidence','novelty_ledger_v2']:
 rows=c.execute('select * from '+tab).fetchall()
 found={t:sum(t.lower() in str(r).lower() for r in rows) for t in terms}
 print('LEDGER',tab,len(rows),'locator matches',found)
print('EXISTING CONTROL')
r=runpy.run_path(str(p/'check.py.txt'))
ev=r['events'][1:]
assert len(ev)==2048 and Counter(ev)=={(1,0):1024,(0,1):1024}
def lag(seq,l):
 return sum(a[0]*b[1] for a,b in zip(seq[l:],seq[:len(seq)-l]))
alt=[(0,1),(1,0)]*1024
group=[(0,1)]*1024+[(1,0)]*1024
print('Synthetic assignment: one row per herald; all surviving A/B tags at a fixed corrected delay; same-trial windows disjoint.')
for name,seq in [('native',ev),('alternating',alt),('grouped',group)]:
 assert Counter(seq)==Counter(ev)
 for i in [0,1]:assert sum(x[i] for x in seq)==1024
 assert lag(seq,0)==0
 a=[lag(seq,l) for l in range(3)]
 print('PERMUTATION',name,'same_trial_histogram',sorted(Counter(seq).items()),'lags',a,'normalized to finite fair marginals',[str(Q(4*x,2048-l)) for l,x in enumerate(a)])
assert [lag(ev,l) for l in range(3)]==[0,474,939]
assert [lag(alt,l) for l in range(3)]==[0,1024,0]
assert [lag(group,l) for l in range(3)]==[0,1,2]
# Existing experimental central counts, NOT a reconstruction of actual joint data.
for name,na,da,nb,db,nh in [('SL',94800,5570000,63800,5860000,17145000),('TL',99000,6130000,62200,6100000,18345000)]:
 pA,pB=Q(na,da),Q(nb,db)
 independent=nh*pA*pB
 expected=[(nh-l)*pA*pB*Q(4*lag(ev,l),2048-l) for l in (1,2)]
 print('ILLUSTRATIVE',name,'independent same sized run',float(independent),'conditional finite-lag ratios extrapolated',[round(float(x),3) for x in expected])
print('All source, trajectory and permutation checks passed. Numbers are model or conditional planning, never measured cross-trial data.')
