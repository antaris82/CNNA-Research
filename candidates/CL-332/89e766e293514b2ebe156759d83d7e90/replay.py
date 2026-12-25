import pathlib,hashlib,subprocess,re,sys,os,json
C=pathlib.Path(sys.argv[1]).resolve();W=pathlib.Path(sys.argv[2]).resolve()
W.mkdir(parents=True,exist_ok=True); R=pathlib.Path.cwd()
BASE='7627d73d9cad5b101892fc3852e9a79f43879569'
MAIN='6242870b6f3020a2dbeb5fb525de94f761d59d49'
assert subprocess.check_output(['git','rev-parse','HEAD']).decode().strip()==MAIN
sha=lambda b:hashlib.sha256(b).hexdigest()
get=lambda rev,p:subprocess.check_output(['git','show',rev+':'+p])
for p in sorted(C.glob('production-pins-*.tsv')):
 for l in p.read_text().splitlines():
  h,m,f=l.split('\t');v=(R/f).read_bytes()
  assert sha(v)==h and get(BASE,f)==v==get(MAIN,f),(m,f)
for p,v in json.loads((C/'support-manifests.json').read_text()).items():
 m=json.loads((R/p/'MANIFEST.json').read_text())
 assert sha((R/p/'MANIFEST.json').read_bytes())==v['sha256']
 assert sorted(m['files'])==sorted(str(f.relative_to(R/p)) for f in (R/p).rglob('*') if f.is_file() and f.name!='MANIFEST.json')
 for f,h in m['files'].items():assert sha((R/p/f).read_bytes())==h
subprocess.run(['lake','build',*('+'+m for m in (C/'stock-roots.txt').read_text().splitlines())],check=True)
F=W/'flat';O=W/'olean';F.mkdir();O.mkdir()
for l in (C/'support.tsv').read_text().splitlines():
 m,h,p=l.split('\t');v=get(MAIN,p)
 assert sha(v)==h and get(BASE,p)==v
 (F/(m+'.lean')).write_bytes(v)
new=(C/'new-order.txt').read_text().splitlines()
for m in new:(F/(m+'.lean')).write_bytes((C/'src'/(m+'.lean')).read_bytes())
order=(C/'build-order.txt').read_text().splitlines()
env=dict(os.environ,LEAN_PATH=str(O)+':'+str(R/'.lake/build/lib/lean'))
for m in order:subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(O/(m+'.olean')),m+'.lean'],cwd=F,env=env,check=True)
for i in range(0,len(order),2):subprocess.run(['leanchecker','--verbose',*order[i:i+2]],cwd=F,env=env,check=True)
for label in ['DependencyAudit','Endpoints','AxiomAudit']:
 p=W/(label+'.lean');p.write_bytes((C/(label+'.lean.txt')).read_bytes())
 with (W/(label+'.log')).open('w') as f:subprocess.run(['lean','-j1','-DwarningAsError=true',p.name],cwd=W,env=env,stdout=f,check=True)
subprocess.run([sys.executable,str(C/'controls.py')],check=True)
subprocess.run([sys.executable,str(C/'source_scan.py'),str(F)],check=True)
print('fresh replay PASS')
