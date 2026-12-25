import pathlib as P, subprocess as S, hashlib, json,re
import sys
W=P.Path(sys.argv[1]).resolve(); C=P.Path(sys.argv[2]).resolve()
B='f904a67a4f30476a6aecf5560bdcd3f1c4cdafd4'; H='6e637766d431192270b5e96e78f8267e70931b4a'; R='acdaca406e29d364f2032593118a9eb1d71076fd'
old=P.Path('candidates/CL-27/0c2093a1c86b4e9ca9b371447ed5d1ee')
new=P.Path('candidates/CL-27/5552422826914b14a2b3864e80670f31')
orig=P.Path('knowledge/reports/PAPER_E/omega_comparison')
pins={}; stock=set()
def get(r,f):return S.check_output(['git','show',r+':'+str(f)])
def sha(b):return hashlib.sha256(b).hexdigest()
def pin(f):
 f=P.Path(f); b=f.read_bytes(); assert get(B,f)==b==get(H,f),f
 pins[str(f)]=sha(b);return b
for p,dig in [(old,'a33adaa037e32265265f551f48dc97624af8fec9562f72f3b63677705051e939'),(new,'68698cda70f883abcf0a705f52245de7b4cab7e49b495a60684eded5e86f3f54')]:
 b=pin(p/'MANIFEST.json');assert sha(b)==dig
 for rel,h in json.loads(b)['files'].items():assert sha(pin(p/rel))==h,(p,rel)
cert=P.Path('PHASE_III/Phase3_0212/NativeRingCertificate.lean')
b=pin(cert); assert b.splitlines()[0]==b'import LocalStar.FiveNonSquare'
assert b.replace(b'-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate NativeRingCertificate.lean, body verbatim; integrated as native module Phase3_0212.NativeRingCertificate.\n',b'')==pin(new/'NativeRingCertificate.lean')
for m in ('NativeRingMacro','RingExamples','PairBudget','OutletBudget','VanishingDark'):
 f=orig/(m+'.lean'); b=pin(f); assert b==get(R,f),f
 if m in ('NativeRingMacro','RingExamples'):
  (C/'src'/f.name).write_bytes(b);(W/'native'/f.name).write_bytes(b)
 else:(W/'study'/f.name).write_bytes(b)
# Reuse the exact old source name without importing the rejected metaprogram.
(W/'history'/'NativeRingTactic.lean').write_bytes((C/'src'/'NativeRingMacro.lean').read_bytes())
hist={p.stem:p for p in old.glob('*.lean') if p.stem!='NativeRingTactic'}
seen=set();order=[]
def visit(m):
 if m in seen:return
 seen.add(m)
 if m=='NativeRingTactic':order.append(m);stock.add('Phase3_0212.NativeRingCertificate');return
 if m not in hist:stock.add(m);return
 f=hist[m];b=pin(f)
 for dep in re.findall(r'^import\s+([^\s]+)',b.decode(),re.M):visit(dep)
 (W/'history'/f.name).write_bytes(b);order.append(m)
visit('NativeCompositionObstruction')
for m in hist:visit(m)
assert len(order)==9
sites={k:0 for k in ('cnna27_ring','cnna27_ring_fast')}
for f in hist.values():
 for k in re.findall(r'\bcnna27_ring(?:_fast)?\b',f.read_text()):sites[k]+=1
assert sites=={'cnna27_ring':59,'cnna27_ring_fast':1},sites
(C/'historical-order.txt').write_text('\n'.join(order)+'\n')
(C/'historical-sites.tsv').write_text(''.join(f'{m}\t{sha(pin(f))}\t{len(re.findall(r"\bcnna27_ring(?:_fast)?\b",f.read_text()))}\n' for m,f in sorted(hist.items())))
(C/'provenance.tsv').write_text(''.join(f'{h}\t{f}\n' for f,h in sorted(pins.items())))
(C/'historical-stock.txt').write_text('\n'.join(sorted(stock))+'\n')
print(order,sites,len(pins))
