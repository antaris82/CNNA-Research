from pathlib import Path
import hashlib,sqlite3,csv,collections,subprocess,tomllib
root=Path.cwd();w=Path('/tmp/dot-p0-integration');c=sqlite3.connect('knowledge/RESEARCH.sqlite')
ids=['CL-307','CL-308','CL-309','CL-310']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def body(p):return hashlib.sha256(b''.join(l for l in p.read_bytes().splitlines(keepends=True) if not l.startswith(b'import '))).hexdigest()
target={};owners={};dirs={}
for id in ids:
 d=Path(c.execute('select candidate_dir from _review_changes where id=?',(id,)).fetchone()[0]);dirs[id]=d
 for p in d.rglob('*.lean'):
  assert p.stem not in target;target[p.stem]=p;owners[p.stem]=id
support={};variants=collections.defaultdict(set)
for id,d in dirs.items():
 for line in (d/'build-order.tsv').read_text().splitlines():
  n,p,*description=line.split('\t');p=Path(p)
  if n in target:
   # Target candidate is authoritative, build-order can name original/extracted/adapted report source.
   if p.exists() and body(p)!=body(target[n]):print('TARGET STUDY VARIANT',id,n,p,'sealed',target[n])
   continue
  if not p.exists():
   print('MISSING SUPPORT SOURCE',id,n,p);continue
  if n in support and sha(p)!=sha(support[n]):
   variants[n].update([str(p),str(support[n])])
  support[n]=p
if variants:print('SUPPORT VARIANTS',dict(variants))
allprod=[Path(p) for p in subprocess.check_output(['git','ls-files','*.lean'],text=True).splitlines() if not p.startswith(('candidates/','knowledge/','CONTINUUM_RESEARCH/','tools/','Verification/'))]
bybody=collections.defaultdict(list)
for p in allprod:bybody[body(p)].append(p)
visited={};deps={};ext=set();unknown=set();cycle=[]
conf=tomllib.load(open('lakefile.toml','rb'));globs={m for l in conf['lean_lib'] for m in l.get('globs',[])}
def walk(n,stack=()):
 if n in stack:cycle.append(stack+(n,));return
 if n in visited:return
 p=target.get(n) or support.get(n)
 if not p:unknown.add(n);return
 visited[n]=p;ds=[]
 for l in p.read_text().splitlines():
  if l.startswith('import '):
   q=l.split()[1]
   if q in support or q in target:
    ds.append(q);walk(q,stack+(n,))
   elif q not in globs:unknown.add(q)
   else:ext.add(q)
 deps[n]=ds
for n in target:walk(n)
with (w/'egroup-mapping.tsv').open('w') as f:
 wr=csv.writer(f,delimiter='\t',lineterminator='\n');wr.writerow(['source_module','owner','source_path','source_sha256','exact_body_production_matches','deps','scope'])
 for n,p in visited.items():
  matches=bybody[body(p)]
  wr.writerow([n,owners.get(n,'support'),p,sha(p),';'.join(str(x) for x in matches),','.join(deps[n]),'existing_body_match' if matches else 'new_target' if n in target else 'required_support_not_production'])
print('Target count',len(target),'all needed local modules',len(visited),'existing exact body matches',sum(bool(bybody[body(p)]) for p in visited.values()))
print('Unknown external inputs',unknown,'module cycles',cycle,'external FQNs',sorted(ext))
print('new support',len([1 for n,p in visited.items() if n not in target and not bybody[body(p)]]))
for n,p in visited.items():
 if n not in target and not bybody[body(p)]: print('REQUIRED SUPPORT',n,p)
