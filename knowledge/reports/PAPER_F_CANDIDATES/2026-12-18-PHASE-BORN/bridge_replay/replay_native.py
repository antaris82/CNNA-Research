"""Replay only the native Paper E/F modules. Requires built native prerequisites."""
from pathlib import Path
import collections, hashlib, json, os, re, subprocess, sys, tempfile, tomllib

if not __debug__:
    raise RuntimeError("Run without Python optimization")
repo = Path.cwd().resolve()
src = Path(__file__).resolve().parent.parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
env["LEAN_PATH"] = str(out) + os.pathsep + os.environ["LEAN_PATH"]
def run(cmd, log):
    r = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (out / log).write_text(r.stdout)
    if r.returncode or re.search(r'error:|warning:|sorryAx|Classical\.choice', r.stdout):
        raise RuntimeError((cmd, r.returncode, r.stdout[-2200:]))
    return r.stdout
version = run(["lean","--version"],"lean-version.log").strip()
assert '4.35.0' in version, version
def digest(b):
    return hashlib.sha256(b).hexdigest()
def imports(s):
    return re.findall(r'^(?:(?:public|private|meta) )?import\s+([^\s]+)',s,re.M)
roots = {repo / x.get("srcDir", ".") for x in tomllib.loads((repo / "lakefile.toml").read_text())["lean_lib"]}
mapping = {}
for root in roots:
    for p in root.rglob('*.lean'):
        mapping.setdefault('.'.join(p.relative_to(root).with_suffix('').parts), set()).add(p)
local = {p.stem:p for p in src.glob('Native*Draft.lean')}
local.update({name:src / (name+'.lean') for name in ['VariableGridDraft','QuadraticEnergyDraft','SequentialEnergyDraft','ReferenceIncrementDraft']})
stack=set()
native={}
order=[]
def visit(name):
    if name in native or name in order:
        return
    assert name not in stack, name
    stack.add(name)
    if name in local:
        p = local[name]
    else:
        matches = mapping.get(name,set())
        assert len(matches)==1, (name,matches)
        p = next(iter(matches))
        assert not name.startswith(('Mathlib','Lean','Bridge.','FoilCandidate.')),name
        assert 'MATHLIB_BRIDGE' not in p.parts
    for m in imports(p.read_text()):
        visit(m)
    stack.remove(name)
    if name in local:
        order.append(name)
    else:
        native[name]=[str(p.relative_to(repo)),digest(p.read_bytes())]
for n in sorted(local):
    visit(n)
closure = json.dumps(native,sort_keys=True,indent=2)+'\n'
(out/'closure.json').write_text(closure)
report = {'lean':version,'native_modules':len(native),'closure_sha256':digest(closure.encode()),'drafts':{}}
for name in order:
    p=local[name]
    code=p.read_text()
    assert not re.search(r'\b(?:sorry|admit|native_decide|classical|axiom|unsafe)\b|\bimport (?:Mathlib|Lean)\b',code),name
    names=re.findall(r'^(?:private )?(?:noncomputable )?(?:theorem|lemma|def|abbrev) ([^\s:(]+)',code,re.M)
    ns=re.search(r'^namespace (.*)$',code,re.M)[1]
    assert len(names)>0 and code.count('end '+ns)==1, name
    run(['lean','-R',str(src),'-o',str(out/(name+'.olean')),str(p)],name+'.build.log')
    run(['leanchecker','-v',name],name+'.replay.log')
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)/(name+'.lean')
        tmp.write_text(re.sub(r'^#print axioms .*\n','',code,flags=re.M).replace('end '+ns,'\n'.join('#print axioms '+n for n in names)+'\nend '+ns))
        msg=run(['lean','-R',td,str(tmp)],name+'.axioms.log')
    lines=[x for x in re.sub(r'\n +',' ',msg).splitlines() if 'axioms' in x]
    assert len(lines)==len(names),(name,len(lines),len(names))
    ax=collections.Counter()
    for line in lines:
        bits=line.split('[')[-1].split(']')[0] if '[' in line else ''
        items=tuple(sorted(a.strip() for a in bits.split(',') if a.strip()))
        assert set(items)<= {'propext','Quot.sound'},line
        ax[','.join(items) or 'none']+=1
    report['drafts'][name]={'sha256':digest(p.read_bytes()),'declarations':len(names),'axiom_sets':dict(ax),'imports':imports(code),'replay':'PASS'}
    print(name,len(names),dict(ax),flush=True)
report['declarations']=sum(v['declarations'] for v in report['drafts'].values())
(out/'status.json').write_text(json.dumps(report,indent=2)+'\n')
print('PASS',report['declarations'],report['native_modules'])
