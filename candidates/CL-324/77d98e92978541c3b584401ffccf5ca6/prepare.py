import pathlib as P,subprocess as S,hashlib,zipfile,re,json
W=P.Path('/tmp/dot-cl324-work'); C=W/'draft'
base='6e637766d431192270b5e96e78f8267e70931b4a';cur='b4bcf299692f1274d2afe8a09019aea3557d29d6';edition='4cdf6e3f827d80365bea7019fc6ecbe928d6efa5';R='e43c4db46ade7de13253370d911426d110a5684b'
def sha(b):return hashlib.sha256(b).hexdigest()
def get(r,f):return S.check_output(['git','show',r+':'+str(f)])
data={}; pins={}; loc={}
with zipfile.ZipFile(W/'archive/Review-e43c4db4.zip') as z,zipfile.ZipFile(W/'archive/Predecessors.zip') as y:
 def index(which):
  n=next(n for n in z.namelist() if n.endswith('/evidence/'+which+'.tsv'))
  return [s.split('\t') for s in z.read(n).decode().splitlines()]
 prod=index('products');products={n:(h,path) for n,h,path in prod}
 prev={sha(y.read(n)):(n,y.read(n)) for n in y.namelist() if n.endswith('.lean')}
 for n,h,path in index('studies'):
  name,b=prev[h];data[n]=b;loc[n]=(path,'Predecessors.zip:'+name)
  assert sha(b)==h
  # Verify any identical canonical source, but don't substitute a changed file.
 for name in z.namelist():
  if '/measurement_prototype/' in name and name.endswith('.lean') and 'parser_reference/' not in name:
   n=P.Path(name).stem;b=z.read(name);assert n not in data or data[n]==b,name
   data[n]=b;loc[n]=(name,'Review-e43c4db4.zip')
for f in P.Path('knowledge/reports/PAPER_E/two_channel_prototype/native').glob('D3*.lean'):
 b=f.read_bytes();assert get(base,f)==get(cur,f)==get(edition,f)==b;data[f.stem]=b;loc[f.stem]=(str(f),'native at edition/claim/replay')
assert sha(data['JointStep'])==products['Phase3_0261.CL288JointStep'][0]
data['JointStep']=b'import Phase3_0261.CL288JointStep\n'
order={};stock=set()
def resolve(n):
 if n in order:return
 if n not in data:
  assert n in products or n.split('.')[0] in ('Lean','Std','Init','Lake'),n
  if n in products:stock.add(n)
  return
 deps=re.findall(r'^(?:(?:public|private) )?import\s+([\w.]+)',data[n].decode(),re.M)
 for d in deps:resolve(d)
 order[n]=[d for d in deps if d in data]
roots=['D3Frequency','D3Start','H11Algebra','LagLengths','D3LateHit']
for n in roots:resolve(n)
# Complete source pin for all archived production modules.
for n,h,f in prod:
 b=P.Path(f).read_bytes();assert sha(b)==h and b==get(base,f)==get(R,f)==get(cur,f),(n,f)
 pins[n]=(h,f)
for i in range(0,len(pins),200):
 (C/f'production-pins-{i//200+1:02}.tsv').write_text(''.join(f'{h}\t{n}\t{f}\n' for n,(h,f) in list(pins.items())[i:i+200]))
for n in order:(W/'flat'/f'{n}.lean').write_bytes(data[n])
(C/'deps.tsv').write_text(''.join(f'{n}\t{sha(data[n])}\t{" ".join(ds)}\t{loc[n][0]}\t{loc[n][1]}\n' for n,ds in order.items()))
(C/'stock-modules.txt').write_text('\n'.join(sorted(stock))+'\n')
(W/'order.json').write_text(json.dumps(order))
print('roots',roots,'study',len(order),'production',len(pins),'direct stock',len(stock))
