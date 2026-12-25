import pathlib as P, hashlib, subprocess as S, zipfile, io, json, os, sys
if len(sys.argv)!=4:raise SystemExit('usage: replay.py CHECKOUT CANDIDATE EMPTY_SCRATCH')
R,C,T=map(lambda x:P.Path(x).resolve(),sys.argv[1:]); T.mkdir(parents=True,exist_ok=True)
assert not any(T.iterdir()),'scratch must be empty'
F=T/'flat';O=T/'olean';F.mkdir();O.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
def get(rev,p):return S.check_output(['git','show',rev+':'+p],cwd=R)
rows=[l.split('\t') for l in [l for f in sorted(C.glob('flat-sources-*.tsv')) for l in f.read_text().splitlines()]]
for k,v in json.loads((C/'support-manifests.json').read_text()).items():
 p=R/k/'MANIFEST.json'; b=p.read_bytes();assert sha(b)==v['sha256']; m=json.loads(b)
 for r,h in m['files'].items():assert sha((R/k/r).read_bytes())==h,(k,r)
for m,h,kind,*args in rows:
 if kind=='new':b=(C/'src'/args[0]).read_bytes()
 elif kind=='git':b=get(*args)
 elif kind=='zip':
  rev,path,member=args
  with zipfile.ZipFile(io.BytesIO(get(rev,path))) as z:b=z.read(member)
 else:raise ValueError(kind)
 assert sha(b)==h,m;(F/(m+'.lean')).write_bytes(b)
for q in sorted(C.glob('production-pins-*.tsv')):
 for l in q.read_text().splitlines():
  m,h,p=l.split('\t');assert sha((R/p).read_bytes())==h,(m,p)
S.run(['lake','build',*['+'+m for m in (C/'stock-roots.txt').read_text().splitlines()]],cwd=R,check=True)
env=os.environ.copy();env['LEAN_PATH']=str(O)+':'+str(R/'.lake/build/lib/lean')
for m,*_ in rows:S.run(['lean','-j1','-DwarningAsError=true','-o',str(O/(m+'.olean')),str(F/(m+'.lean'))],env=env,cwd=F,check=True)
mods=[m for m,*_ in rows]
for i in range(0,len(mods),2):S.run(['leanchecker','--verbose',*mods[i:i+2]],env=env,cwd=F,check=True)
for k in ['AxiomAudit','DependencyAudit','Endpoints']:
 p=T/(k+'.lean'); p.write_bytes((C/(k+'.lean.txt')).read_bytes())
 with (T/(k+'.log')).open('wb') as f:S.run(['lean','-j1','-DwarningAsError=true',str(p)],env=env,cwd=T,stdout=f,stderr=S.STDOUT,check=True)
S.run([sys.executable,str(C/'controls.py')],check=True)
