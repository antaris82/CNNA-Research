"""Run the six existing project controls from the pinned candidate and compare archived stdout."""
from pathlib import Path
import sys,subprocess as sp,hashlib,json
assert __debug__
root=Path(sys.argv[1]).resolve()
d=next(root.glob('candidates/CR-chatgpt-0b251*/72959abf512d4fa8854b0b30c6661a2d'))
out={}
sha=lambda b:hashlib.sha256(b).hexdigest()
for a in ['gf','active','critical','observer','order','transport']:
 p=d/(a+'_controls.py')
 l=d/(a+('_' if a in ['gf','order'] else '-')+'controls.log')
 j=sp.run([sys.executable,'-I','-B',p],stdout=sp.PIPE,stderr=sp.PIPE,cwd=d,check=True)
 assert not j.stderr and j.stdout==l.read_bytes(),(p,j.stdout,l.read_bytes())
 out[p.name]={'code':sha(p.read_bytes()),'log':l.name,'sha256':sha(j.stdout),'output':j.stdout.decode().splitlines()}
print(json.dumps(out,indent=2,sort_keys=True))
