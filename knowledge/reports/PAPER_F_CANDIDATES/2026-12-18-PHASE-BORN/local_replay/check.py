from pathlib import Path
import os, re, sys, subprocess
dir = Path.cwd()
def run(cmd, log, env):
    with open(log, 'w') as stream:
        result = subprocess.run(cmd,env=env,stdout=stream,stderr=subprocess.STDOUT)
    msg = Path(log).read_text()
    if result.returncode or re.search(r'(?:sorryAx|error:|warning:|admit|native_decide)',msg):
        print(msg[:3500])
        raise SystemExit(result.returncode or 1)
    return msg
for name in sys.argv[1:]:
    path = Path('src', name+'.lean')
    text=path.read_text()
    mathlib='import Mathlib' in text
    e=dict(os.environ,LEAN_PATH=str(dir/'olean')+':'+Path('bridge-path' if mathlib else 'native-path').read_text().strip(), LEAN_NUM_THREADS="2")
    out=Path('olean',name+'.olean')
    run(['lean','-R','src','-o',str(out),str(path)],name+'.log',e)
    run(['leanchecker','-v',name],name+'.replay.log',e)
    ns=re.search('^namespace (.*)$',text,re.M)[1]
    names=re.findall(r'^(?:private )?(?:noncomputable )?(?:theorem|lemma|def|abbrev) ([a-zA-Z₀-₉0-9_]+)',text,re.M)
    audit=Path(name+'Audit.lean')
    audit.write_text(re.sub(r'^#print axioms .*$', '',text,flags=re.M)+'\n'+'\n'.join('#print axioms '+ns+'.'+n for n in names)+'\n')
    res=run(['lean',str(audit)],name+'.axioms.log',e)
    lines=[line for line in re.sub(r'\n +',' ',res).splitlines() if 'axioms' in line]
    assert len(lines)==len(names),(name,len(names),len(lines))
    assert not re.search(r"\b(?:sorryAx|admit|native_decide|axiom|sorry)\b",text)
    axioms={a.strip() for line in lines if '[' in line for a in line.split('[')[-1].split(']')[0].split(',')}
    assert not (axioms-({'propext','Quot.sound','Classical.choice'} if mathlib else {'propext','Quot.sound'})),axioms
    print(name,len(names),'named declarations checked',sorted(axioms),flush=True)
