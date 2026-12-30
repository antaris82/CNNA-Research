"""Read the pinned catalogue after the normal replay. Invoke from Study with a local checkout."""
import json, csv, gzip, subprocess, sys, pathlib, sqlite3, hashlib
root=pathlib.Path(sys.argv[1]).resolve()
kb=root/'knowledge'
expected='302b5257d275d47a4ea4ddda203c3683c40347a0'
def require(ok, what):
    if not ok: raise ValueError(what)
def run(*cmd):
    return subprocess.check_output(cmd,cwd=root,text=True)
require(run('git','write-tree').strip()==expected,'different index tree')
require(not run('git','diff','--name-only').strip(),'unstaged files')
def query(mode,*terms,limit=1000):
    return json.loads(run(sys.executable,'-B','knowledge/query.py',mode,*terms,'--limit',str(limit)))
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
uri=(kb/'RESEARCH.sqlite').as_uri()+'?mode=ro'
with sqlite3.connect(uri,uri=True) as db:
    head=db.execute('SELECT head FROM _review_catalogue_head').fetchone()[0]
    require(head=='df0b2df2f1ed4982871356ab95c0fec2','catalogue head')
    threads=db.execute('SELECT * FROM threads ORDER BY thread').fetchall()
    pairs=db.execute("SELECT thread,record_id FROM thread_members WHERE record_id IN ('P78','P56') ORDER BY record_id,thread").fetchall()
    inventory=pathlib.Path(__file__).parent/'inputs'/'path_inventory.tsv'
    with inventory.open(encoding='utf-8') as fp:
        rows=list(csv.DictReader(fp,delimiter='\t'))
    module_counts={}
    for layer in ('native','comparison'):
        configured={row['module'] for row in rows if row['category']==layer+'_configured'}
        cited={row['module'] for row in rows if row['category']==layer+'_configured' and row['directly_cited']=='1'}
        anchors={r[0] for r in db.execute('SELECT DISTINCT module FROM anchors WHERE layer=?',(layer,))}
        require(anchors<=configured,'module set mismatch')
        module_counts[layer]=dict(configured=len(configured),with_anchor=len(anchors),linked=len(cited),linked_without_anchor=len(cited-anchors))
    memberships=db.execute('SELECT COUNT(*) FROM thread_members').fetchone()[0]
summary=query('summary')
anchors=query('anchor','omegaHeight_step')
reuse=query('reuse','omegaHeight_step')
r56,=query('record','P56')
r78,=query('record','P78')
t=query('thread','F06')
decl='LocalStar.Rootless.omegaHeight_step'
anchor,=[r for r in anchors if r['anchor_id']==decl]
src=root/anchor['path']
require('theorem omegaHeight_step ' in src.read_text().splitlines()[int(anchor['line'])-1],'anchor location')
require({x['record_id'] for x in reuse if x['anchor_id']==decl}=={'P78'},'reuse')
require({'P78','P56'} <= {x['record_id'] for x in t},'thread membership')
require(bool(query('search','response',limit=5)),'empty example search')
require(bool(query('obligations',limit=1)),'empty proof obligations')
with gzip.open(kb/'host0206'/'environment.tsv.gz','rt',encoding='utf-8') as f:
    env,=[r for r in csv.DictReader(f,delimiter='\t') if r['record']=='C' and r['name']==decl]
result=dict(module_counts=module_counts,thread_memberships=memberships,tree=expected,catalogue_event=head,counts={k:summary[k] for k in ('anchors','records','proof_obligations','record_anchor_links','module_queue')},
   threads=[x[0] for x in threads],thread_F06_size=len(t),example_memberships=pairs,
   example_anchor=anchor,source_sha256=sha(src),reuse=[x['record_id'] for x in reuse if x['anchor_id']==decl],
   records={r['id']:r['topic'] for r in (r56,r78)},
   immediate_type_names=sorted(set(env['allTypeDeps'].split())),immediate_value_names=sorted(set(env['allValueDeps'].split())))
print(json.dumps(result,sort_keys=True,ensure_ascii=False,indent=2))
