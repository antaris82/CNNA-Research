from pathlib import Path
import hashlib,sqlite3,csv,collections,subprocess,tomllib,zipfile,io,re
root=Path.cwd();w=Path('/tmp/dot-p0-integration')
def sha(b):return hashlib.sha256(b).hexdigest()
def body(b):return sha(b''.join(l for l in b.splitlines(keepends=True) if not l.startswith(b'import ')))
def git(r,f):return subprocess.check_output(['git','show',f'{r}:{f}'])
ed='4cdf6e3f827d80365bea7019fc6ecbe928d6efa5';d=Path('candidates/CL-324/77d98e92978541c3b584401ffccf5ca6')
za=git(ed,'knowledge/reports/PAPER_E/two_channel_prototype/archive/Review-e43c4db4.zip');ya=git(ed,'knowledge/reports/PAPER_E/two_channel_prototype/archive/Predecessors.zip')
assert sha(za)=='eaab13c0a61f13888201f3b088aed5cab1a9c1db72258dd77b74f8317476a54b'
assert sha(ya)=='4906700b4b4ae6c58aeb49ef7bb07b6f9fc6b9becb10b589ba088e015a40be4a'
data={};source={}
with zipfile.ZipFile(io.BytesIO(za)) as z,zipfile.ZipFile(io.BytesIO(ya)) as y:
 def index(k):
  return [line.split('\t') for line in z.read(next(n for n in z.namelist() if n.endswith('/evidence/'+k+'.tsv'))).decode().splitlines()]
 prod={n:(h,p) for n,h,p in index('products')};prev={sha(y.read(n)):(n,y.read(n)) for n in y.namelist() if n.endswith('.lean')}
 for n,h,p in index('studies'):
  f,b=prev[h];assert sha(b)==h;data[n]=b;source[n]='Predecessors.zip:'+f
 for f in z.namelist():
  if '/measurement_prototype/' in f and f.endswith('.lean') and 'parser_reference/' not in f:
   n=Path(f).stem;b=z.read(f);assert n not in data or b==data[n];data[n]=b;source[n]='Review-e43c4db4.zip:'+f
for p in Path('knowledge/reports/PAPER_E/two_channel_prototype/native').glob('D3*.lean'):
 b=git(ed,str(p));data[p.stem]=b;source[p.stem]=f'{ed}:{p}'
target={}
for p in d.rglob('*.lean'):
 target[p.stem]=p;data[p.stem]=p.read_bytes();source[p.stem]=str(p)
assert len(target)==72
# Preserve actual JointStep source identity, map body to productive existing CL288JointStep.
allprod=[Path(p) for p in subprocess.check_output(['git','ls-files','*.lean'],text=True).splitlines() if not p.startswith(('candidates/','knowledge/','CONTINUUM_RESEARCH/','tools/','Verification/'))]
bybody=collections.defaultdict(list)
for p in allprod:bybody[body(p.read_bytes())].append(p)
v={};deps={};ext={}
def walk(n,stack=()):
 assert n not in stack,(n,stack)
 if n in v:return
 if n not in data:
  if n in prod:
   h,p=prod[n];h2=sha(Path(p).read_bytes());assert h==h2,(n,p);ext[n]=(h,p)
  else:assert n.split('.')[0] in ('Lean','Std','Init','Lake'),n
  return
 v[n]=data[n]
 ds=re.findall(r'^(?:(?:public|private) )?import\s+([\w.]+)',data[n].decode(),re.M)
 for q in ds:walk(q,stack+(n,))
 deps[n]=[q for q in ds if q in data]
for n in target:walk(n)
with (w/'cl324-mapping.tsv').open('w') as f:
 wr=csv.writer(f,delimiter='\t',lineterminator='\n');wr.writerow(['module','owner','source','source_sha256','exact_body_production_matches','deps','scope'])
 for n,b in v.items():wr.writerow([n,'CL-324' if n in target else 'archive support',source[n],sha(b),';'.join(map(str,bybody[body(b)])),','.join(deps[n]),'existing_body_match' if bybody[body(b)] else 'new_target' if n in target else 'required_support_not_production'])
print('Archive SHA256 exact; targets',len(target),'local closure',len(v),'prod body matches',sum(bool(bybody[body(b)]) for b in v.values()),'external archived production roots exact',len(ext))
print('archive support not production',sum(n not in target and not bybody[body(b)] for n,b in v.items()))
