"""Check the commands in the typeset examples and the dependency rule on the pinned checkout."""
from pathlib import Path
import csv, hashlib, importlib.util, json, shlex, subprocess, sys, tempfile
study = Path(__file__).resolve().parent
pdf = study.parent.parent / 'Y.1' / 'CNNA_Y1R5_EN.pdf'
root = Path(sys.argv[1]).resolve()

def check(test, why):
    if not test:
        raise ValueError(why)

def run(*cmd):
    return subprocess.check_output(cmd,cwd=root,text=True)

check(run('git','write-tree').strip() == '302b5257d275d47a4ea4ddda203c3683c40347a0','different index tree')
check(not run('git','diff','--name-only').strip(),'unstaged tracked changes')
commands = [
    'python3 knowledge/query.py summary',
    'python3 knowledge/query.py search response --limit 5',
    'python3 knowledge/query.py anchor omegaHeight_step',
    'python3 knowledge/query.py reuse omegaHeight_step',
    'python3 knowledge/query.py record P78',
    'python3 knowledge/query.py thread F06 --limit 100',
    'python3 knowledge/query.py record P56',
    "git grep -n omegaHeight_step -- '*.lean'",
]
for mode in ([],['-layout']):
    page = run('pdftotext',*mode,'-f','5','-l','5',str(pdf),'-')
    lines = [s.strip() for s in page.splitlines() if s.strip().startswith(('python3 knowledge/query.py','git grep'))]
    check(lines==commands,'text extraction differs')
results = []
for command in lines:
    args = shlex.split(command)
    out = run(*args)
    if args[0]=='python3':
        obj = json.loads(out)
        check(bool(obj),'no matches for '+command)
        results.append(len(obj) if isinstance(obj,list) else 'summary')
    else:
        check('PrimitiveOmegaCore.lean:1192:' in out, 'missing source')
        results.append('source line 1192')
check(results[1]==5 and results[5]==38,'limit or thread count')
source = root/'knowledge/review_identity.py'
check(hashlib.sha256(source.read_bytes()).hexdigest()=='162eb4102218d98a599c4f64219b206826cf3367f265cd0e62629cec7f6f336c','wrong identity implementation')
spec=importlib.util.spec_from_file_location('study_identity',source)
ident=importlib.util.module_from_spec(spec)
spec.loader.exec_module(ident)
tracked=[]
original=ident.rev
def observe(record):
    tracked.append(record)
    return original(record)
ident.rev=observe
fields='record name module kind internal levelParams typeHash valueHash allTypeDeps allValueDeps'.split()
with tempfile.TemporaryDirectory() as work:
    path=Path(work)/'fixture.tsv'
    with path.open('w',newline='',encoding='utf-8') as f:
        writer=csv.writer(f,delimiter='\t')
        writer.writerow(fields)
        for name,td,vd in [('X','A B','Y A'),('Y','X','A'),('B','A',''),('A','B','')]:
            writer.writerow(['C',name,'Example','test','0','','t'+name,'v'+name,td,vd])
    graph=ident.KernelClosure(path)
check(graph.digest('A')==graph.digest('B') and graph.digest('X')==graph.digest('Y'),'components')
check(len(tracked)==2 and all(r[0]=='native-scc-v2' for r in tracked),'record versions')
record,=[r for r in tracked if [x[0] for x in r[1]]==['X','Y']]
check(record[2]==[('A',graph.digest('A')),('B',graph.digest('B'))],'external declaration list')
print(json.dumps(dict(commands=lines,results=results,components=[['A','B'],['X','Y']],outgoing_names=[x[0] for x in record[2]],same_target_component=True),indent=2))
