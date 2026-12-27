"""Run from a writable copy with the native stock on LEAN_PATH. Outputs go to a fresh directory."""
from pathlib import Path
import tempfile, os, re, sys, subprocess, hashlib
root=Path(__file__).resolve().parent
src=root/'src'
modules='FundedRead FundedTail FundedPhase FundedDecoder FundedWindow FundedFlux ProtectedClock PacketCorrelation AxisCurrent CurrentTransport RadiationBridge'.split()
assert set(p.stem for p in src.glob('*.lean'))==set(modules)
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=False)
os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ['LEAN_PATH']
def execute(cmd,log):
    print('$',' '.join(cmd).replace(str(out),'<output>'),file=log,flush=True)
    job=subprocess.run(cmd,cwd=src,stdout=log,stderr=subprocess.STDOUT)
    print('exit',job.returncode,file=log,flush=True)
    job.check_returncode()
with (out/'build.log').open('w') as log:
    execute(['lean','--version'],log)
    decl=[]
    for mod in modules:
        f=src/(mod+'.lean')
        s=f.read_text()
        assert not re.search(r'\b(sorry|axiom|admit|native_decide|classical|Classical|unsafe|Mathlib|simpa)\b|\bsimp\b(?! only)|^#|^set_option linter',s,re.M)
        print(hashlib.sha256(f.read_bytes()).hexdigest(),f.name,file=log)
        ns=re.findall(r'^namespace (\S+)',s,re.M)
        assert len(ns)==1
        decl += [(kind,ns[0]+'.'+name) for kind,name in re.findall(r'^(theorem|def) (\w+)',s,re.M)]
        execute(['lean','-j1','-DwarningAsError=true','-o',str(out/(mod+'.olean')),f.name],log)
    for name in modules:
        execute(['leanchecker','--verbose',name],log)
    assert len(set(d for k,d in decl))==len(decl)
    (out/'Probes.lean').write_text('import RadiationBridge\nimport ProtectedClock\n'+'\n'.join('#print axioms '+d for k,d in decl)+'\n')
    execute(['lean','-j1','-DwarningAsError=true',str(out/'Probes.lean')],open(out/'axioms.log','w'))
    lines=(out/'axioms.log').read_text().splitlines()[1:-1]
    assert len(lines)==len(decl)
    for (kind,d),line in zip(decl,lines):
        assert line.startswith("'"+d+"' ")
        if line.endswith('does not depend on any axioms'):continue
        ax=re.search(r'axioms: \[(.*?)\]$',line)
        assert ax and set(ax[1].split(', ')) <= {'propext','Quot.sound'},line
    print('Isolated replay PASS. Public theorems',sum(k=='theorem' for k,d in decl),'public probes',len(lines),file=log)
