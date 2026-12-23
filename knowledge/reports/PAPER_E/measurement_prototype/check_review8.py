"""Reproduce the new controls. No checkout writes. Run from any directory."""
from pathlib import Path
from hashlib import sha256
import subprocess as sp
import sys
import re
root=Path(__file__).resolve().parent

def require(test, name):
    if not test: raise RuntimeError(name)

records=(root/'SHA256SUMS').read_text().splitlines()
for line in records:
    digest,name=line.split('  ',1)
    require(sha256((root/name).read_bytes()).hexdigest()==digest,name)
print('manifest files checked',len(records))
for line in (root/'dot8support/upstream.tsv').read_text().splitlines():
    name,digest,source=line.split('\t')
    folder='adapter' if name=='TwinMirror' else 'dot8support'
    local='CL287Orientation' if name=='Orientation' else name
    b=(root/folder/(local+'.lean')).read_bytes()
    if name=='Peak':
        require(b.startswith(b'import CL287Orientation\n'),source)
        b=b.replace(b'import CL287Orientation\n',b'import Orientation\n',1)
    require(sha256(b).hexdigest()==digest,source)
print('mirror source pins verified')
modules=[x for x in root.glob('*/*.lean') if x.parent.name!='evidence']
require(len(modules)==len(set(x.stem for x in modules))==394,'module inventory')
for file in modules:
    require(not re.search(r'\b(sorry|admit|native_decide|Classical|Mathlib)\b',file.read_text()),file.name)
print('module inventory and text scan passed')
for command in ['many8/check','dot8/clock_check','numerics/ray_independent',
                'numerics/finite_margin','numerics/padding_check']:
    result=sp.check_output([sys.executable,'-B',str(root/(command+'.py'))],cwd=root)
    expected=(root/'evidence'/(Path(command).name+'_8.log')).read_bytes()
    require(result==expected,command)
    print(command,'OK')
print('These are finite controls. For proof compilation and kernel replay run replay.py separately.')

result=sp.check_output([sys.executable,"-B",str(root/"numerics/variable_check.py")],cwd=root)
require(result==(root/"dot8-variable/variable_check.log").read_bytes(),"variable gaps")
print("numerics/variable_check OK")
