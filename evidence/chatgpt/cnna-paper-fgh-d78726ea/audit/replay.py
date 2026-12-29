"""Replay a selected group, paper or the N/D and CL-209 roots on a clean source checkout."""
import os,sys,subprocess as sp,tempfile,csv,shutil,re,argparse
from pathlib import Path
if not __debug__:raise SystemExit('Run without -O')
parser=argparse.ArgumentParser()
parser.add_argument('checkout',type=Path)
parser.add_argument('selection',nargs='*',help='Group IDs, or F G H. No selection means all.')
parser.add_argument('--library',type=Path,help='Optional independently verified native .olean tree. By default run Lake.')
args=parser.parse_args()
root=args.checkout.resolve()
audit=Path(__file__).resolve().parent
def read(n):
 with (audit/(n+'.tsv')).open(encoding='utf-8') as fp:return list(csv.DictReader(fp,delimiter='\t'))
sp.run([sys.executable,str(audit/'verify.py'),str(root)],check=True)
v=sp.check_output(['lean','--version'],text=True,cwd=root)
assert '4.35.0' in v,v
print(v,flush=True)
rows=read('anchors')
cl={x['module']:x for x in read('closure')}
selected=[a for a in rows if not args.selection or a['group'] in args.selection or a['group'][0] in args.selection]
if not selected:raise ValueError('Selection is empty')
needed={};targets={};outside=set()
def visit(k):
 if k in needed:return
 r=cl[k]
 for d in r['imports'].split():visit(d)
 needed[k]=r
for r in selected:
 k=r['module']
 if k not in cl:
    item='/'.join(r['path'].split('/')[:3]) if r['layer']=='C' else 'CONTINUUM_RESEARCH/MATHLIB_BRIDGE'
    outside.add(item)
    continue
 assert r['path']==cl[k]['path']
 visit(k)
 targets.setdefault(k,set()).add(r['fqn'])
native=[k for k,d in needed.items() if d['layer']=='N']
env=dict(os.environ,LEAN_NUM_THREADS='1')
if not args.library and native:
 sp.run(['lake','-KwarningAsError=true','build']+['+'+k+':olean' for k in native],cwd=root,env=env,check=True)
lib=args.library.resolve() if args.library else root/'.lake/build/lib/lean'
for k in native:assert (lib/(k.replace('.','/')+'.olean')).exists(),k
with tempfile.TemporaryDirectory() as t:
 work=Path(t)
 env['LEAN_PATH']=t+os.pathsep+str(lib)
 for k,d in needed.items():
    if d['layer']=='N':continue
    name=k+'.lean'
    shutil.copyfile(root/d['path'],work/name)
    sp.run(['lean','-j1','-DwarningAsError=true',name,'-o',k+'.olean'],cwd=t,env=env,check=True)
 for k,names in targets.items():
    print('checking',k,flush=True)
    rep=sp.check_output(['leanchecker','--verbose',k],cwd=t,env=env,text=True,stderr=sp.STDOUT)
    assert 'replaying '+k in rep,rep
    (work/'CheckOne.lean').write_text('import '+k+'\n'+''.join('#check '+v+'\n#print axioms '+v+'\n' for v in sorted(names)))
    out=sp.check_output(['lean','-j1','-DwarningAsError=true','CheckOne.lean'],cwd=t,env=env,text=True)
    for n in names:assert re.search("'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[(?:(?:propext|Quot.sound)[, ]*)+\])",out),out
    print(rep,out,flush=True)
print('Replayed',len(targets),'roots.')
if outside:
 print('NOT replayed in this command. Use the separate project or the replay instructions in these candidate folders:')
 print('\n'.join(sorted(outside)))
 sys.exit(2)
