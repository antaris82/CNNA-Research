import pathlib as P,subprocess as S,hashlib,json,re
import sys
W=P.Path(sys.argv[1]).resolve();C=P.Path(sys.argv[2]).resolve();F=W/'study'
base='f904a67a4f30476a6aecf5560bdcd3f1c4cdafd4';current='6e637766d431192270b5e96e78f8267e70931b4a';original='acdaca406e29d364f2032593118a9eb1d71076fd'
orig=P.Path('knowledge/reports/PAPER_E/omega_comparison')
prior=json.loads((C/'study-manifests.json').read_text())
pins={};flat={};order=[];seen=set();stock=set()
def sha(b):return hashlib.sha256(b).hexdigest()
def get(rev,f):return S.check_output(['git','show',rev+':'+str(f)])
def pin(f):
 f=P.Path(f);b=f.read_bytes();assert get(base,f)==b==get(current,f),f;pins[str(f)]=sha(b);return b
for cl,v in prior.items():
 f=P.Path(v['path']);b=pin(f);assert sha(b)==v['digest']
 for rel,h in json.loads(b)['files'].items():assert sha(pin(f.parent/rel))==h
 for src in (f.parent/'src').glob('*.lean'):
  if src.stem=='JointStep' or cl=='CL-295':continue
  flat[src.stem]=(src,'sealed study support '+cl)
for m in ('SixArm','TreeCellCoordinates','OmegaCellTreeN','ContactTreeN'):
 fs=[P.Path(x) for x in S.check_output(['git','ls-files','knowledge/reports']).decode().splitlines() if x.endswith('/'+m+'.lean')]
 assert len(fs)==1,(m,fs);flat[m]=(fs[0],'CL-295 stock study')
f=P.Path('knowledge/reports/PAPER_H/relational_motion/src/JointStep.lean');assert pin(f)==pin('PHASE_III/Phase3_0261/CL288JointStep.lean')
flat['JointStep']=(f,'exact import adapter')
for m in ('PairBudget','OutletBudget','VanishingDark','NativeRingMacro'):
 f=orig/(m+'.lean');assert pin(f)==get(original,f);flat[m]=(f,'original study')
def visit(m):
 if m in seen:return
 seen.add(m)
 if m not in flat:stock.add(m);return
 f,k=flat[m];b=pin(f)
 if m=='JointStep':b=b'import Phase3_0261.CL288JointStep\n'
 for dep in re.findall(r'^import\s+([^\s]+)',b.decode(),re.M):visit(dep)
 (F/(m+'.lean')).write_bytes(b);order.append((m,str(f),k,sha(b)))
visit('VanishingDark')
(C/'study-order.tsv').write_text(''.join('\t'.join(a)+'\n' for a in order))
(C/'study-pins.tsv').write_text(''.join(f'{h}\t{p}\n' for p,h in sorted(pins.items())))
(C/'study-stock.txt').write_text('\n'.join(sorted(stock))+'\n')
(C/'study-manifests.json').write_text(json.dumps(prior,indent=2)+'\n')
print(len(order),len(pins),len(stock))
