"""Build the seven native D1 modules on a prepared CNNA LEAN_PATH, then replay and inspect them."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile
import time

root = Path(__file__).resolve().parent
modules = ['CutOperator', 'CutBalance', 'CutLimit', 'CutBest', 'CutBudget', 'CutReal', 'CutSpace']
prefix = 'LocalStar.Rootless.AdaptiveHS.'
sources = {m: (root/'lean'/(m+'.lean')).read_text(encoding='utf8') for m in modules}
imports = {m: re.findall(r'^import (.+)$', s, re.M) for m,s in sources.items()}
stock = sorted({d for imp in imports.values() for d in imp if d not in modules})
if sys.argv[1:] == ['--targets']:
    print(' '.join('+'+m+':olean' for m in stock))
    raise SystemExit
if not __debug__ or len(sys.argv)!=2 or not os.environ.get('LEAN_PATH'):
    raise SystemExit('Use python3 replay.py OUTSIDE_DIRECTORY with a prepared LEAN_PATH, without -O')
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
assert out != root/'checks'
env = dict(os.environ, LEAN_NUM_THREADS='1')
with tempfile.TemporaryDirectory() as td:
    dest = Path(td)
    env['LEAN_PATH'] = os.pathsep.join([str(dest)]+[str(Path(x).resolve()) for x in env['LEAN_PATH'].split(os.pathsep) if x])
    def run(*cmd, query=None):
        for retry in range(5):
            p = sp.run(cmd, input=query, cwd=dest, capture_output=True, text=True, env=env)
            if p.returncode != -9 or retry==4:
                break
            print('Signal 9. Retrying', *cmd, flush=True)
            time.sleep(5)
        if p.returncode != 0:
            print(p.stdout,p.stderr)
            raise SystemExit('Failed '+str(cmd))
        return p.stdout+p.stderr
    version = run('lean','--version')
    assert 'version 4.35.0,' in version
    index = []
    kernel = []
    builds = []
    for m in modules:
        print('Checking',m,flush=True)
        s = sources[m]
        assert not re.search(r'\b(sorry|axiom|admit|unsafe|partial|native_decide|Classical|classical|Mathlib|simpa|noncomputable)\b',s)
        assert not re.search(r'\bsimp\b(?! only)',s)
        assert 'namespace '+prefix[:-1] in s
        assert s.endswith('end '+prefix[:-1]+'\n')
        p=dest/(m+'.lean')
        p.write_bytes((root/'lean'/p.name).read_bytes())
        digest=hashlib.sha256(p.read_bytes()).hexdigest()
        decl=list(re.finditer(r'^(theorem|def|abbrev) (\w+)',s,re.M))
        assert decl
        for i,k in enumerate(decl):
            n=s.count('\n',0,k.start())+1
            j=decl[i+1].start() if i+1<len(decl) else s.index('\nend '+prefix[:-1])
            last=s[:j].rstrip().count('\n')+1
            index.append([m,k[1],prefix+k[2],str(n),str(last),digest])
        cmd=['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',m+'.olean',m+'.lean']
        msg=run(*cmd)
        assert not msg.strip(),msg
        builds.append(' '.join(cmd)+'  exit=0')
        replay=run('leanchecker','--verbose',m)
        assert replay.strip()=='replaying '+m,replay
        kernel.append(replay.strip())
    names=[r[2] for r in index]
    assert len(set(names))==len(names)
    query='import CutSpace\n'+''.join('#print axioms '+n+'\n' for n in names)
    ax=run('lean','-j1','-DwarningAsError=true','--stdin',query=query)
    got=[]
    for line in ax.splitlines():
        p=re.fullmatch(r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
        assert p,line
        got.append(p[1])
        assert all(w.strip() in {'propext','Quot.sound'} for w in p[2].split(',')) if p[2] else True
    assert got==names
    print('Probing exact statement signatures', flush=True)
    tests=(root/'signatures.txt').read_text(encoding='utf8')
    result=run('lean','-j1','-DwarningAsError=true','--stdin',query=tests)
    assert 'sorryAx' not in result and 'Classical.choice' not in result
    (out/'signatures.log').write_text(result,encoding='utf8')
    (out/'axioms.log').write_text(ax,encoding='utf8')
    (out/'kernel.log').write_text('\n'.join(kernel)+'\n')
    (out/'build.log').write_text(version+'\n'.join(builds)+'\n')
    with (out/'native.tsv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['module','kind','declaration','line','last','sha256'])
        w.writerows(index)
    print('PASS',len(kernel),'modules,',len(names),'axiom queries,',sum(r[1]=='theorem' for r in index),'theorems')
