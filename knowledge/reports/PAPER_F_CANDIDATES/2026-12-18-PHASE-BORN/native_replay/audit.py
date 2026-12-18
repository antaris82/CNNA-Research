from pathlib import Path
import os, re, sys, subprocess, json, hashlib, collections
src=Path(sys.argv[1]).resolve(); repo=Path(sys.argv[2]).resolve(); out=Path(sys.argv[3]).resolve()
out.mkdir(parents=True,exist_ok=True)
env=os.environ.copy()
summary={}
def call(cmd, name):
    r=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (out/name).write_text(r.stdout)
    assert r.returncode==0 and not re.search(r'error:|warning:|sorryAx',r.stdout), (cmd,r.returncode,r.stdout[-2000:])
    return r.stdout
for p in sorted(src.glob('Native*Draft.lean')):
    name=p.stem; code=p.read_text()
    assert not re.search(r'\b(?:sorry|admit|native_decide|classical|axiom)\b|\bimport (?:Mathlib|Lean)\b',code)
    names=re.findall(r'^(?:private )?(?:noncomputable )?(?:theorem|lemma|def|abbrev) ([^\s:(]+)',code,re.M)
    ns=re.search(r'^namespace (.*)$',code,re.M)[1]
    tmp=src/(name+'Audit.lean')
    tmp.write_text(re.sub(r'^#print axioms .*\n','',code,flags=re.M).replace('end '+ns,'\n'.join('#print axioms '+n for n in names)+'\nend '+ns))
    call(['lean','-R',str(src),'-o',str(out/(name+'.olean')),str(p)],name+'.build.log')
    env['LEAN_PATH']=str(out)+':'+os.environ['LEAN_PATH']
    call(['leanchecker','-v',name],name+'.replay.log')
    msg=call(['lean',str(tmp)],name+'.axioms.log')
    tmp.unlink()
    lines=[x for x in re.sub(r'\n +',' ',msg).splitlines() if 'axioms' in x]
    assert len(lines)==len(names),(len(lines),len(names))
    ax=collections.Counter()
    for line in lines:
        bits=line.split('[')[-1].split(']')[0] if '[' in line else ''
        items=tuple(sorted(a.strip() for a in bits.split(',') if a.strip()))
        assert set(items)<= {'propext','Quot.sound'},line
        ax[','.join(items) or 'none']+=1
    summary[name]={'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'declarations':len(names),'axiom_sets':dict(ax),'imports':re.findall(r'^import (.+)$',code,re.M),'replay':'PASS'}
    print(name,summary[name],flush=True)
(out/'native-status.json').write_text(json.dumps(summary,indent=2)+'\n')
