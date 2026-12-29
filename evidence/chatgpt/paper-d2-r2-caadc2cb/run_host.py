from pathlib import Path
import csv
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[2]
src = here / 'D2'
out = Path(tempfile.mkdtemp(prefix='cnna-d2-r2-'))
print('Logs', out, flush=True)
version = (repo / 'lean-toolchain').read_text().strip()
if version != 'leanprover/lean4:v4.35.0':
    raise SystemExit('Wrong toolchain pin')
raw = (here / 'declarations.tsv').read_text()
rows = list(csv.DictReader(raw.splitlines(), delimiter='\t'))
modules = list(dict.fromkeys(r['module'] for r in rows))
if modules != ['D2.Scalar','D2.Window','D2.Energy','D2.Arc','D2.Endpoint','D2.Native']:
    raise SystemExit('Module order changed')
names = {r['name'] for r in rows}
if len(rows) != len(names) or len(names) != 133:
    raise SystemExit('Declaration mismatch')
for r in rows:
    file = here / r['path']
    data = file.read_bytes()
    if hashlib.sha256(data).hexdigest() != r['sha256']:
        raise SystemExit('Hash mismatch at '+str(file))
    line = data.decode().splitlines()[int(r['first'])-1]
    if not line.startswith(r['kind']+' '+r['name'].removeprefix('CNNA.D2.')):
        raise SystemExit('Range mismatch for '+r['name'])
shutil.copytree(src, out / 'D2')
env = dict(os.environ, LEAN_NUM_THREADS='1')
manifest = []
def run(key, cmd, wd, e):
    p = subprocess.run(list(map(str,cmd)), cwd=wd, env=e,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (out / (key+'.log')).write_bytes(p.stdout)
    manifest.append(dict(key=key, cwd=str(wd), command=list(map(str,cmd)), exit=p.returncode,
        sha256=hashlib.sha256(p.stdout).hexdigest()))
    (out / 'jobs.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(key, p.returncode, flush=True)
    return p.returncode, p.stdout.decode(errors='replace')

rc, v = run('version',['lean','--version'],repo,env)
if rc or 'version 4.35.0' not in v:
    raise SystemExit('Unexpected Lean version')
rc, root = run('prefix',['lean','--print-prefix'],repo,env)
if rc:
    raise SystemExit(rc)
bin_dir = Path(root.strip()) / 'bin'
env['LEAN_PATH'] = str(out)
issues = []
success = set()
index = {}
for m in modules:
    key = m.split('.')[1]
    if m == 'D2.Native':
        if '--reuse-host' in sys.argv:
            if not os.environ.get('CNNA_VERIFIED_LEAN_PATH'):
                raise SystemExit('Set CNNA_VERIFIED_LEAN_PATH after verification')
            stock = os.environ['CNNA_VERIFIED_LEAN_PATH']
        else:
            base = dict(os.environ, LEAN_NUM_THREADS='1')
            rc, _ = run('stock',['lake','build','+Phase3_0269.HeldBudget'],repo,base)
            if rc:
                issues.append('stock')
                continue
            rc, stock = run('path',['lake','env','printenv','LEAN_PATH'],repo,base)
            if rc:
                issues.append('stock-path')
                continue
        paths = [str((repo / s).resolve()) for s in stock.strip().split(os.pathsep) if s]
        env['LEAN_PATH'] = os.pathsep.join([str(out)] + paths)
    p = out / 'D2' / (key+'.lean')
    deps = set(re.findall(r'^import (D2\.[\w.]+)',p.read_text(),re.M))
    if deps - success:
        issues.append(m+' import blocked')
        continue
    rc, log = run(key, [bin_dir/'lean','-R',out,'-j1','-DElab.async=false',
        '-o',p.with_suffix('.olean'),p],out,env)
    if rc:
        issues.append(m+' compile')
        continue
    if 'warning:' in log:
        issues.append(m+' warning')
    success.add(m)
    rc, ker = run(key+'.kernel',[bin_dir/'leanchecker','--verbose',m],out,env)
    if rc or m not in ker:
        issues.append(m+' kernel')
    query = out / ('Query'+key+'.lean')
    expected = [r['name'] for r in rows if r['module']==m]
    query.write_text('import '+m+'\nset_option pp.fullNames true\n'+''.join(
        '#check @'+n+'\n#print axioms '+n+'\n' for n in expected))
    rc, probes = run(key+'.types',[bin_dir/'lean','-j1',query],out,env)
    found = re.findall(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", probes,re.M)
    if rc or len(found)!=len(expected) or {a for a,_ in found}!=set(expected):
        issues.append(m+' coverage')
    for name, ax in found:
        active = sorted(a.strip() for a in ax.split(',') if a.strip())
        index[name] = active
        if set(active)-{'propext','Quot.sound'}:
            issues.append(name+' axioms '+str(active))
summary = dict(modules=sorted(success),declarations=index,issues=issues)
(out/'report.json').write_text(json.dumps(summary,indent=2)+'\n')
print('Builds',len(success),'probes',len(index),'issues',issues,flush=True)
if issues or set(index)!=names or success!=set(modules):
    raise SystemExit(1)
