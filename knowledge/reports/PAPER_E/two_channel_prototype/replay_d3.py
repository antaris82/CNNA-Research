"""Lean 4.35.0, prebuilt source-matched production tree, fresh study closure."""
import argparse, concurrent.futures as cf, hashlib, os, re, subprocess as sp, tempfile, zipfile
from pathlib import Path
root = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('repository',type=Path)
cli.add_argument('--out',type=Path,required=True)
cli.add_argument('--jobs',type=int,default=2)
args=cli.parse_args()
out=args.out.resolve()
out.mkdir(parents=True,exist_ok=True)
repo=args.repository.resolve()
lib=repo/'.lake/build/lib/lean'
def digest(b):
    return hashlib.sha256(b).hexdigest()
def require(ok, msg):
    if not ok:
        raise SystemExit(msg)
version=sp.check_output(['lean','--version'],text=True).strip()
require('version 4.35.0,' in version,version)
data={}
with zipfile.ZipFile(root/'archive/Review-e43c4db4.zip') as z, zipfile.ZipFile(root/'archive/Predecessors.zip') as y:
    def index(which):
        name=next(n for n in z.namelist() if n.endswith('/evidence/'+which+'.tsv'))
        return [s.split('\t') for s in z.read(name).decode().splitlines()]
    prod=index('products')
    for n,h,path in prod:
        require(digest((repo/path).read_bytes())==h,path+' differs from production manifest')
    prev={digest(y.read(n)):y.read(n) for n in y.namelist() if n.endswith('.lean')}
    for n,h,path in index('studies'):
        data[n]=prev[h]
    for name in z.namelist():
        if '/measurement_prototype/' in name and name.endswith('.lean') and 'parser_reference/' not in name:
            n=Path(name).stem
            require(n not in data or data[n]==z.read(name),name)
            data[n]=z.read(name)
added=sorted(p.stem for p in (root/'native').glob('D3*.lean'))
require(len(added)==7,'need seven D3 sources')
for n in added:
    data[n]=(root/'native'/(n+'.lean')).read_bytes()
products={n:h for n,h,_ in prod}
if 'JointStep' in data:
    require(digest(data['JointStep'])==products['Phase3_0261.CL288JointStep'],'JointStep mismatch')
    data['JointStep']=b'import Phase3_0261.CL288JointStep\n'
order={}
def resolve(n):
    if n in order:
        return
    if n not in data:
        require(n in products or n.split('.')[0] in ('Lean','Std','Init','Lake'),n+' not pinned')
        return
    deps=re.findall(r'^(?:(?:public|private) )?import\s+([\w.]+)',data[n].decode(),re.M)
    for d in deps:
        resolve(d)
    order[n]=[d for d in deps if d in data]
for n in added:
    resolve(n)
print(version,len(prod),'production source hashes verified;',len(order),'study builds',flush=True)
(out/'deps.tsv').write_text(''.join(n+'\t'+digest(data[n])+'\t'+' '.join(ds)+'\n' for n,ds in order.items()))
with tempfile.TemporaryDirectory() as td:
    wd=Path(td)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join((str(wd),str(lib))),LEAN_NUM_THREADS='2')
    def run(cmd,inp=None):
        proc=sp.run(cmd,input=inp,env=env,cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if proc.returncode:
            raise RuntimeError(str(cmd)+'\n'+proc.stdout)
        return proc.stdout
    jobs={}
    def build(n):
        for d in order[n]:
            jobs[d].result()
        (wd/(n+'.lean')).write_bytes(data[n])
        result=run(['lean','-j1','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
        if result.strip():
            print(n,result,flush=True)
    with cf.ThreadPoolExecutor(args.jobs) as executor:
        for n in order:
            jobs[n]=executor.submit(build,n)
        for i,n in enumerate(order):
            jobs[n].result()
            print(i+1,n,flush=True)
    audit='import Lean\n'+''.join('import '+n+'\n' for n in added)+"""
open Lean Elab Command
set_option maxHeartbeats 0 in
#eval show CommandElabM Unit from do
  let e ← getEnv
  let mods := #[NAMES]
  let mut seen := 0
  let mut count := 0
  let mut thms := 0
  for m in e.header.moduleNames, modData in e.header.moduleData do
    if mods.contains m then
      seen := seen + 1
      for ci in modData.constants do
        count := count + 1
        if let .thmInfo _ := ci then thms := thms + 1
        let axs ← Lean.collectAxioms ci.name
        IO.println s!"{m} {ci.name} {axs}"
        if axs.any (fun x => x != BTpropext && x != BTQuot.sound) then throwError "axiom"
  if seen != mods.size then throwError "missing module"
  IO.println s!"Checked {count} constants ({thms} theorem constants) in {seen} modules"
""".replace('NAMES',','.join(chr(96)+n for n in added)).replace('BT',chr(96))
    axs=run(['lean','-j2','-DwarningAsError=true','--stdin'],audit)
    (out/'axioms.log').write_text(axs)
    print(axs.splitlines()[-1],flush=True)
    replayed=[]
    names=list(order)
    for i in range(0,len(names),10):
        group=names[i:i+10]
        lines=run(['leanchecker','--verbose',*group]).splitlines()
        require(sorted(lines)==sorted('replaying '+n for n in group),str(lines))
        replayed.extend(sorted(lines))
        print(len(replayed),'replayed',flush=True)
    (out/'kernel.log').write_text('\n'.join(replayed)+'\n')
    print('PASS',len(replayed),'kernel replays')
