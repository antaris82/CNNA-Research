from pathlib import Path
import collections, csv, hashlib, json, os, re, subprocess, sys
here = Path(__file__).resolve().parent
repo = Path.cwd()
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
def require(cond, msg):
    if not cond:
        raise SystemExit(msg)
def read_table(file):
    with (here/'audit'/file).open() as f:
        return list(csv.DictReader(f, delimiter='\t'))
rows = read_table('modules.tsv')
mods = [r['module'] for r in rows]
require(len(mods) == len(set(mods)) == 68, 'Expected 68 modules')
require((repo/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.35.0','Toolchain pin')
require(json.loads((repo/'lake-manifest.json').read_text())['packages']==[],'Native packages')
env = dict(os.environ, LEAN_NUM_THREADS='1')
def run(args, data=None):
    p = subprocess.run(args, text=True, input=data, capture_output=True, env=env)
    if p.returncode or p.stderr:
        (out/'failure.log').write_text(p.stdout+p.stderr)
        raise SystemExit('Command failed: '+str(args))
    return p.stdout
version = run(['lean','--version']).strip()
require('version 4.35.0,' in version,version)
lib = repo/'.lake/build/lib/lean'
result = {}
kernel = []
for r in rows:
    m = r['module']
    src = repo/r['file']
    require(hashlib.sha256(src.read_bytes()).hexdigest()==r['sha256'],m+' source hash')
    imports = re.findall(r'^(?:public )?import (\S+)',src.read_text(),re.M)
    require(set(imports)<=set(mods), m+' unlisted import')
    base = lib/m.replace('.','/')
    require(Path(str(base)+'.olean').exists(),m+' missing olean')
    decls = json.loads(Path(str(base)+'.ilean').read_text())['decls']
    lines = src.read_text().splitlines()
    for name,pos in decls.items():
        first,last = pos[4]+1,pos[2]+1
        tok = lines[first-1].strip().split()[0]
        if name.startswith('_private') or '✝' in name or tok == 'notation':
            continue
        require(tok in {'theorem','def','abbrev','instance','class','structure','inductive'}, name+' kind '+tok)
        require(name not in result, name+' duplicate')
        result[name] = [m,first,last,tok]
    replay = run(['leanchecker','--verbose',m])
    require(('replaying '+m) in replay.splitlines(),m+' replay missing')
    kernel.append(replay)
(out/'kernel.log').write_text(version+'\n'+''.join(kernel))
print('Replayed',len(mods),'modules, probing',len(result),'declarations',flush=True)
imp = ''.join('import '+m+'\n' for m in mods)
opts = 'set_option pp.fullNames true\n'
ordered = sorted(result)
probe = imp+opts+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in ordered)
ans = run(['lean','-DwarningAsError=true','--stdin'],probe)
(out/'signatures.log').write_text(ans)
matches = re.findall(r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])$",ans,re.M)
require([n for n,_ in matches]==ordered,'Axiom output incomplete or reordered')
counts = collections.Counter()
table = ['declaration\tmodule\tfirst\tlast\tkind\taxioms']
for n,raw in matches:
    axioms = sorted(raw.split(', ')) if raw else []
    require(set(axioms)<={'propext','Quot.sound'},n+' unexpected axiom '+raw)
    profile = ', '.join(axioms) or 'none'
    counts[profile] += 1
    table.append('\t'.join(map(str,[n,*result[n],profile])))
(out/'profiles.tsv').write_text('\n'.join(table)+'\n')
print(version, len(result), 'declarations', sum(v[3]=='theorem' for v in result.values()), 'theorems', dict(counts))
