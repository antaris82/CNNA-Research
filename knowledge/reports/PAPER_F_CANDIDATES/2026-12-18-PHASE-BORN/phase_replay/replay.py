"""Run from the root with LEAN_PATH set by lake env. The build directory must be new."""
import sys, os, re, json, hashlib, subprocess, tomllib
from pathlib import Path
if not __debug__: raise RuntimeError("run without -O")
src=Path(__file__).resolve().parents[1]
repo=Path.cwd()
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=False)
env=os.environ.copy()
env['LEAN_PATH']=str(out)+os.pathsep+os.environ['LEAN_PATH']
def run(cmd,log):
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,env=env,text=True)
    (out/log).write_text(p.stdout)
    if p.returncode or re.search(r'error:|warning:|sorryAx|Classical\.choice',p.stdout):
        raise RuntimeError((cmd,p.returncode,p.stdout[-1500:]))
    return p.stdout
def digest(b):return hashlib.sha256(b).hexdigest()
ver=run(['lean','--version'],'version.log').strip()
assert '4.35.0' in ver
old=json.loads((src/'bridge_replay/status.json').read_text())['drafts']
local={p.stem:p for p in src.glob('*Draft.lean') if p.stem.startswith(('Native','FixedPhase','ArmVacuum','TransportVacuum'))}
targets=sorted(set(local)-set(old))
assert {'FixedPhaseReadDraft','NativeSeamDurationDraft','NativeTwoPortBudgetDraft','NativePhaseIncrementDraft','NativePhaseDurationDraft','ArmVacuumDraft'}<=set(targets)
roots={repo/x.get('srcDir','.') for x in tomllib.loads(Path('lakefile.toml').read_text())['lean_lib']}
mapping={}
for root in roots:
    for p in root.rglob('*.lean'):
        mapping.setdefault('.'.join(p.relative_to(root).with_suffix('').parts),set()).add(p)
deps={}
order=[]
stack=set()
def imports(p):
    return re.findall(r'^(?:(?:public|private|meta) )?import\s+([^\s]+)',p.read_text(),re.M)
def visit(n):
    if n in deps or n in order:return
    assert n not in stack,n
    stack.add(n)
    if n in local:
        p=local[n]
    else:
        matches=mapping.get(n,set())
        assert len(matches)==1,(n,matches)
        p=next(iter(matches))
        assert not n.startswith(('Mathlib','Lean','Bridge.','FoilCandidate.')) and 'MATHLIB_BRIDGE' not in p.parts
    for m in imports(p):visit(m)
    stack.remove(n)
    if n in local:order.append(n)
    else: deps[n]=[str(p.relative_to(repo)),digest(p.read_bytes())]
for n in targets:visit(n)
closure=json.dumps(deps,sort_keys=True,indent=2)+'\n'
(out/'closure.json').write_text(closure)
stats={}
for n in order:
    p=local[n]
    code=p.read_text()
    assert not re.search(r'\b(?:sorry|admit|native_decide|classical|axiom|unsafe)\b|\bimport (?:Mathlib|Lean)\b',code),n
    if n in old:assert old[n]['sha256']==digest(p.read_bytes())
    run(['lean','-R',str(src),'-o',str(out/(n+'.olean')),str(p)],n+'.build.log')
    run(['leanchecker','-v',n],n+'.replay.log')
    stats[n]=dict(sha256=digest(p.read_bytes()),source_theorems=len(re.findall(r'^(?:private )?theorem ',code,re.M)),imports=imports(p),replay='PASS')
    print(n,stats[n]['source_theorems'],flush=True)
for p in sorted((src/'phase_replay').glob('*controls.py')):
    run([sys.executable,'-B',str(p)],p.stem+'.log')
report=dict(lean=ver,native_modules=len(deps),closure_sha256=digest(closure.encode()),drafts=stats,targets=targets)
(out/'status.json').write_text(json.dumps(report,indent=2)+'\n')
print('PASS',len(targets),sum(stats[n]['source_theorems'] for n in targets),len(deps))
from collections import Counter
audit=(src/'phase_replay/Audit.lean.txt').read_text()
assert {n for n in re.findall(r'^import (\w+)$',audit,re.M) if n!='Lean'}==set(stats)
(out/'All.lean').write_text(audit)
lines=run(['lean',str(out/'All.lean')],'all.tsv').splitlines()
assert lines[-1]=='COUNT\t'+str(len(lines)-1)
rows=[l.split('\t') for l in lines[:-1]]
assert all(len(r)==4 and r[0] in stats for r in rows)
q={m:Counter(r[3] for r in rows if r[0]==m) for m in stats}
assert all(q.values()) and len(rows)==sum(sum(x.values()) for x in q.values())
evidence=dict(sha256=digest((out/'all.tsv').read_bytes()),all_declarations=len(rows),modules=q)
(out/'axioms.json').write_text(json.dumps(evidence,indent=2,sort_keys=True)+'\n')
print('AXIOMS',len(rows),sum(sum(q[m].values()) for m in targets),Counter(r[3] for r in rows))
