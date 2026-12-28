# Claude: input check for host request 30e5c3f0 (CL-322, CL-323).
import json,hashlib,subprocess,re
W='/home/claude/host322/'; R='/home/claude/cc-notes'; q=json.load(open(W+'request.json')); S,B=q['source_commit'],q['base_commit']
g=lambda *x:subprocess.check_output(['git','-C',R,*x]); sha=lambda b:hashlib.sha256(b).hexdigest()
tree={}
def blobs(c):
    if c not in tree: tree[c]={l.split('\t',1)[1]:l.split()[2] for l in g('ls-tree','-r',c).decode().splitlines()}
    return tree[c]
need=set()
def content(c,p): return g('cat-file','blob',blobs(c)[p])
r={}
r['tree_ok']=g('rev-parse',S+'^{tree}').decode().strip()==q['source_tree']; r['parent_ok']=g('rev-parse',S+'^').decode().strip()==B
r['pins']=len(q['input_sha256']); r['bad_pins']=[p for p,h in q['input_sha256'].items() if p not in blobs(S) or sha(content(S,p))!=h]
r['changed']=g('diff','--name-status',B,S).decode().splitlines(); r['only_reports_added']=all(re.match(r'A\tknowledge/reports/OPTIONAL_(CHOICE_FREE_IO_CL322|NATIVE_RING_CL323)/',x) for x in r['changed'])
r['main']=g('rev-parse','origin/main').decode().strip()
# registered sources and configuration unchanged on main since the base, for every pinned input
r['pins_changed_on_main']=[p for p in q['input_sha256'] if blobs(r['main']).get(p)!=blobs(S).get(p) and p in blobs(B)]
for k,a in q['acceptances'].items():
    m=json.loads(content(S,a['candidate_manifest'])); d=a['candidate_manifest'].rsplit('/',1)[0]; e=json.loads(content(S,a['path']))
    r[k]=dict(event=sha(content(S,a['path']))==a['sha256'],state=e['state'],revision=e['resolution_revision']==a['candidate_digest']==sha(content(S,a['candidate_manifest'])),files=len(m['files']),bad_files=[f for f,h in m['files'].items() if sha(content(S,d+'/'+f))!=(h if isinstance(h,str) else h.get('sha256'))],authors=m['proof_authors'])
imp=lambda b:re.findall(rb'^import (\S+)',b,re.M); body=lambda b:re.sub(rb'^import .*\n?',b'',b,flags=re.M).strip()
r['mapping']={}
for k,L in q['source_mapping'].items():
    o=[]
    for x in L:
        n=content(S,x['path']); s=content(x['source_commit'],x['source_path'])
        cand='candidates/%s/%s/src/%s.lean'%(k,q['acceptances'][k]['claim'],x['module'])
        o.append(dict(module=x['module'],owner=x['owner'],new_hash=sha(n)==x['sha256'],source_hash=sha(s)==x['source_sha256'],body_equal=body(n)==body(s),identical=n==s,imports=[i.decode() for i in imp(n)],import_change=[(a.decode(),b.decode()) for a,b in zip(imp(s),imp(n)) if a!=b],equals_accepted_target=(cand in blobs(S) and content(S,cand)==n)))
    r['mapping'][k]=o
bad=[]; same=0
path={m:p for p in blobs(S) if p.endswith('.lean') and not p.startswith(('candidates/','knowledge/')) for m in ['.'.join(p[:-5].split('/')[-2:])]}
for x in q['source_reuse']:
    s=content(x['source_commit'],x['source_path']); ok=sha(s)==x['source_sha256'] and any(m in path and body(content(S,path[m]))==body(s) for m in x['matches']); same+=ok
    if not ok: bad.append(x['module'])
r['reuse']=dict(total=len(q['source_reuse']),equal=same,bad=bad)
tok=re.compile(rb'\b(sorry|admit|native_decide|Classical|Mathlib|unsafe|extern|implemented_by|run_cmd|initialize|elab|syntax|macro_rules|macro|partial|IO|Nat|Int|Rat|Fin)\b|#eval|^\s*axiom\b',re.M); code=lambda b:re.sub(rb'--.*',b'',re.sub(rb'/-.*?-/',b'',b,flags=re.S))
r['tokens']={x['module']:sorted({t.group(0).decode().strip() for t in tok.finditer(code(content(S,x['path'])))}) for L in q['source_mapping'].values() for x in L}
json.dump(r,open(W+'out/inputs_check.json','w'),indent=1); print(json.dumps({k:v for k,v in r.items() if k not in('mapping','changed')},indent=1))
for k,L in r['mapping'].items():
    for x in L: print(k,x)
