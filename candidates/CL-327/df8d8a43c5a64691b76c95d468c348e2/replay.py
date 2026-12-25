# Run from clean repository at 61819a154813d00f3993b0e12198d8b98e730551.
# Usage: python3 replay.py /absolute/candidate /absolute/empty-scratch
import pathlib,hashlib,subprocess,sys,zipfile,io,os,re
C=pathlib.Path(sys.argv[1]).resolve(); W=pathlib.Path(sys.argv[2]).resolve()
R=pathlib.Path.cwd(); W.mkdir(parents=True,exist_ok=True); F=W/'flat'; O=W/'olean';F.mkdir();O.mkdir()
sha=lambda b:hashlib.sha256(b).hexdigest()
get=lambda rev,p:subprocess.check_output(['git','show',rev+':'+p],cwd=R)
B='3c2bc9ec32a36b62164d07fce1dc75ee4bca0c9b';T='61819a154813d00f3993b0e12198d8b98e730551'
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=R).decode().strip()==T
modules=[]
for f in sorted(C.glob('production-pins-*.tsv')):
 for l in f.read_text().splitlines():
  h,m,p=l.split('\t'); v=(R/p).read_bytes()
  assert sha(v)==h and get(B,p)==v==get(T,p),(m,p)
  modules.append(m)
archive={}
order=[]
for l in (C/'flat_sources.tsv').read_text().splitlines():
 m,h,kind,rev,p,*extra=l.split('\t')
 if kind=='git':b=get(rev,p)
 else:
  if p not in archive:archive[p]=zipfile.ZipFile(io.BytesIO(get(rev,p)))
  b=archive[p].read(extra[0])
 assert sha(b)==h,(m,p)
 (F/(m+'.lean')).write_bytes(b); order.append(m)
new='RadiativeTerminal PhaseRows SettledRows WriterTerminal H17Wiring H17Settlement ReleaseBudget BridgeNoGo'.split()
for m in new:(F/(m+'.lean')).write_bytes((C/'src'/(m+'.lean')).read_bytes())
# Build complete actual production import set first. Dependencies are contained in the listed module set.
subprocess.run(['lake','build',*('+'+m for m in modules)],cwd=R,check=True)
env=dict(os.environ,LEAN_PATH=str(O)+':'+str(R/'.lake/build/lib/lean'))
for m in order+new:
 subprocess.run(['lean','-j1','-DwarningAsError=true','-o',str(O/(m+'.olean')),m+'.lean'],cwd=F,env=env,check=True)
subprocess.run(['leanchecker','--verbose',*new],cwd=W,env=env,check=True)
for name in ['AxiomAudit','DependencyAudit','Endpoints']:
 target=W/(name+'.lean');target.write_bytes((C/(name+'.lean.txt')).read_bytes())
 with (W/(name+'.log')).open('w') as out:
  subprocess.run(['lean','-j1','-DwarningAsError=true',target.name],cwd=W,env=env,stdout=out,check=True)
subprocess.run([sys.executable,str(C/'controls.py')],check=True)
print('PASS')
