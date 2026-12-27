# Claude: independent input check for host request 703f8a72 (E group, CL-307..310). Data only; nothing from the request is executed.
import json,hashlib,subprocess,re,collections
W='/home/claude/host270/'; R='/home/claude/cnna-research'
q=json.load(open(W+'request.json')); S,B=q['source_commit'],q['base_commit']
g=lambda *x:subprocess.check_output(['git','-C',R,*x]); sha=lambda b:hashlib.sha256(b).hexdigest()
def blob(c,p):
    try: return g('show',f'{c}:{p}')
    except subprocess.CalledProcessError: return None
out={}
out['tree_ok']=g('rev-parse',S+'^{tree}').decode().strip()==q['source_tree']; out['parent_ok']=g('rev-parse',S+'^').decode().strip()==B
out['base_ancestor_of_main']=subprocess.run(['git','-C',R,'merge-base','--is-ancestor',B,'origin/main']).returncode==0
out['pins']=len(q['input_sha256']); out['pins_bad']=[p for p,h in q['input_sha256'].items() if blob(S,p) is None or sha(blob(S,p))!=h]
mainchg=g('diff','--name-only',B,'origin/main').decode().split(); out['main_changes_since_base_non_event']=[p for p in mainchg if not p.startswith('knowledge/events/')]
out['acceptances_ok']={k:sha(blob('origin/main',v['path']))==v['sha256'] and json.loads(blob('origin/main',v['path']))['state']=='candidate_accepted' and json.loads(blob('origin/main',v['path']))['change_id']==k for k,v in q['acceptances'].items()}
ch=g('diff','--name-status','--no-renames',B,S).decode().splitlines(); new=set(q['new_modules'].values())
out['unexpected_changes']=[c for c in ch if not((c.startswith('A\t') and c[2:] in new) or c in('M\tlakefile.toml','M\ttools/export/ExportDeps_All.lean'))]
strip=lambda b:re.sub(rb'^import .*$',b'',b,flags=re.M).strip()
# accepted candidate manifests and their files (hash-checked), plus support.tsv pins (hash-checked)
allowed={}; mans={}
binds=dict(q['support_manifest_bindings']); 
for k,d in q['candidate_digests'].items():
    if k not in binds:
        ds=[p for p in g('ls-tree','-d','--name-only',S,f'candidates/{k}/').decode().split()]
        for dd in ds:
            if sha(blob(S,dd+'/MANIFEST.json'))==d: binds[k]=[dd,d]
    assert binds[k][1]==d,k
for k,(d,dg) in binds.items():
    mb=blob(S,d+'/MANIFEST.json'); ok=sha(mb)==dg; m=json.loads(mb)
    files=m.get('files') or {}
    if isinstance(files,list): files={f['path']:f['sha256'] for f in files}
    fb=[f for f,h in files.items() if sha(blob(S,d+'/'+f) or b'')!=h]
    mans[k]=dict(dir=d,digest_ok=ok,files=len(files),bad=fb,proof_authors=m.get('proof_authors'))
    for f in files:
        if f.endswith('.lean'): allowed[d+'/'+f]=strip(blob(S,d+'/'+f))
    st=blob(S,d+'/support.tsv')
    if st and k in q['candidate_digests']:
        for line in st.decode().splitlines():
            h,p=line.split('\t')[:2]
            b=blob(S,p); 
            if b is None or sha(b)!=h: mans[k].setdefault('support_bad',[]).append(p)
            elif p.endswith('.lean'): allowed[p]=strip(b)
out['manifests']=mans
inv=collections.defaultdict(list)
for p,b in allowed.items(): inv[b].append(p)
match={}; miss=[]
for m,p in q['new_modules'].items():
    s=strip(blob(S,p)); 
    if s in inv: match[m]=sorted(inv[s])[:3]
    else: miss.append(m)
out['new_modules']=len(q['new_modules']); out['matched']=len(match); out['missing']=miss
# imports of new modules: only other new modules or registered retained modules
reg=set(q['retained_modules']); newm=set(q['new_modules']); badimp={}
lake=set(re.findall(r'"([\w.]+)"',blob(S,'lakefile.toml').decode()))
for m,p in q['new_modules'].items():
    imps=re.findall(r'^import (\S+)\s*$',blob(S,p).decode(),re.M)
    b=[i for i in imps if i not in newm and i not in reg]
    if b: badimp[m]=b
out['imports_outside_new_or_retained']=badimp
ret_direct=set()
for m,p in q['new_modules'].items(): ret_direct|=set(re.findall(r'^import (\S+)\s*$',blob(S,p).decode(),re.M))&reg
out['retained_directly_imported']=len(ret_direct); out['retained_not_direct']=sorted(reg-ret_direct)
tok=re.compile(rb'\b(sorry|native_decide|Classical|Mathlib|admit|unsafe|implemented_by|extern|initialize|run_cmd|run_elab|run_meta|macro|macro_rules|elab|elab_rules|syntax|IO|axiom)\b|#eval|\b(Nat|Int|Rat|Fin)\b',re.M)
def code(b): b=re.sub(rb'/-.*?-/',b'',b,flags=re.S); return re.sub(rb'--.*',b'',b)
out['tokens']={m:sorted(set(x.group(0).decode() for x in tok.finditer(code(blob(S,p))))) for m,p in q['new_modules'].items() if tok.search(code(blob(S,p)))}
out['support_modules_match_detail']={m:v for m,v in match.items()}
json.dump(out,open(W+'out/inputs_check.json','w'),indent=1)
print(json.dumps({k:v for k,v in out.items() if k!='support_modules_match_detail'},indent=1)[:6000])
