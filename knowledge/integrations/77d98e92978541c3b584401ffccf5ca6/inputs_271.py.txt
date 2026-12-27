# Claude: independent input check for Dot host request 5893f197 (CL-324 R2, Phase3_0271). Data only; nothing from the request is executed.
import json,hashlib,subprocess,re,collections,zipfile,io
W='/home/claude/host271/'; R='/home/claude/cnna-research'
q=json.load(open(W+'request.json')); S,B=q['source_commit'],q['base_commit']
g=lambda *x:subprocess.check_output(['git','-C',R,*x]); sha=lambda b:hashlib.sha256(b).hexdigest()
def blob(c,p):
    try: return g('show',f'{c}:{p}')
    except subprocess.CalledProcessError: return None
out={}
out['tree_ok']=g('rev-parse',S+'^{tree}').decode().strip()==q['source_tree']; out['parent_ok']=g('rev-parse',S+'^').decode().strip()==B
out['base_is_main']=g('rev-parse','origin/main').decode().strip()
out['base_ancestor_of_main']=subprocess.run(['git','-C',R,'merge-base','--is-ancestor',B,'origin/main']).returncode==0
out['pins']=len(q['input_sha256']); out['pins_bad']=[p for p,h in q['input_sha256'].items() if blob(S,p) is None or sha(blob(S,p))!=h]
mainchg=g('diff','--name-only',B,'origin/main').decode().split(); out['main_changes_since_base_non_event']=[p for p in mainchg if not p.startswith('knowledge/events/')]
acc={}
for k,v in q['acceptances'].items():
    b=blob('origin/main',v['path']); e=json.loads(b); acc[k]=dict(sha_ok=sha(b)==v['sha256'],state=e.get('state'),change=e.get('change_id'),actor=e.get('actor'),revision=e.get('resolution_revision'))
out['acceptances']=acc
ch=g('diff','--name-status','--no-renames',B,S).decode().splitlines(); new=set(q['new_modules'].values())
out['unexpected_changes']=[c for c in ch if not((c.startswith('A\t') and c[2:] in new) or c in('M\tlakefile.toml','M\ttools/export/ExportDeps_All.lean'))]
# manifest
C='candidates/CL-324/77d98e92978541c3b584401ffccf5ca6'; mb=blob(S,C+'/MANIFEST.json'); m=json.loads(mb)
out['manifest']=dict(digest_ok=sha(mb)==q['candidate_digests']['CL-324'],digest=sha(mb),proof_authors=m['proof_authors'],proof_authors_match=sorted(m['proof_authors'])==sorted(q['proof_authors']['CL-324']),files=len(m['files']),bad=[f for f,h in m['files'].items() if sha(blob(S,C+'/'+f) or b'')!=h],same_at_main=blob('origin/main',C+'/MANIFEST.json')==mb)
out['acceptance_revision_matches_manifest']=acc['CL-324']['revision']==sha(mb)
# archives
Z={}
for n,v in q['archive_bindings'].items():
    b=blob(v['commit'],v['path']); Z[n]=zipfile.ZipFile(io.BytesIO(b)); out.setdefault('archives',{})[n]=sha(b)==v['sha256']
def src(s):
    if ':' in s and s.split(':')[0] in Z: a,p=s.split(':',1); return Z[a].read(p)
    if ':' in s: c,p=s.split(':',1); return blob(c,p)
    return blob(S,s)
strip=lambda b:re.sub(rb'^import .*$',b'',b,flags=re.M).strip()
imps=lambda b:re.findall(r'^import (\S+)\s*$',b.decode(),re.M)
mp={}; bad=[]
for e in q['source_mapping']:
    nb=blob(S,e['path']); sb=src(e['source'])
    r=dict(new_sha_ok=sha(nb)==e['sha256'],src_found=sb is not None,src_sha_ok=sb is not None and sha(sb)==e['source_sha256'],body_equal=sb is not None and strip(nb)==strip(sb),byte_equal=sb==nb,imports_ok=imps(nb)==e['imports'])
    if e['owner']=='CL-324': r['in_manifest']=e['source'].startswith(C+'/') and e['source'][len(C)+1:] in m['files'] and m['files'][e['source'][len(C)+1:]]==e['source_sha256']
    mp[e['module']]=r
    if not all(r.values()) and not (r['byte_equal'] is False and all(v for k,v in r.items() if k!='byte_equal')): bad.append(e['module'])
out['source_mapping']=dict(n=len(mp),modules_equal_new=set(mp)==set(q['new_modules']),bad=bad,byte_equal=sum(r['byte_equal'] for r in mp.values()),cl324_in_manifest=sum(r.get('in_manifest',False) for r in mp.values()),mapping_sha_ok=None)
# candidate src files all mapped?
srcfiles=[f for f in m['files'] if f.startswith('src/') and f.endswith('.lean')]
mapped={e['source'][len(C)+1:] for e in q['source_mapping'] if e['owner']=='CL-324'}
out['candidate_src_lean']=len(srcfiles); out['candidate_src_unmapped']=sorted(set(srcfiles)-mapped)
# reuse
ru=[]
for e in q['source_reuse']:
    sb=src(e['source']); r=dict(module=e['module'],src_sha_ok=sb is not None and sha(sb)==e['source_sha256'])
    r['body_equal']=all(blob(S,'PHASE_III/'+x.replace('.','/')+'.lean') is not None and strip(blob(S,'PHASE_III/'+x.replace('.','/')+'.lean'))==strip(sb) for x in e['matches'])
    r['match_registered_at_base']=all(blob(B,'PHASE_III/'+x.replace('.','/')+'.lean') is not None for x in e['matches'])
    ru.append(r)
out['reuse']=dict(n=len(ru),bad=[r for r in ru if not(r['src_sha_ok'] and r['body_equal'] and r['match_registered_at_base'])])
out['statement_reuse']={k:dict(target_exists=blob(S,'PHASE_III/'+v.replace('.','/')+'.lean') is not None) for k,v in q['verified_statement_reuse'].items()}
# imports
reg=set(q['retained_modules']); newm=set(q['new_modules']); badimp={}; ret_direct=set()
for mo,p in q['new_modules'].items():
    i=imps(blob(S,p)); b=[x for x in i if x not in newm and x not in reg]
    if b: badimp[mo]=b
    ret_direct|=set(i)&reg
out['imports_outside_new_or_retained']=badimp; out['retained_directly_imported']=len(ret_direct); out['retained_not_direct']=sorted(reg-ret_direct)
out['modules_list_ok']=set(q['modules'])==newm|reg and len(q['modules'])==len(newm)+len(reg)
tok=re.compile(rb'\b(sorry|native_decide|Classical|Mathlib|admit|unsafe|implemented_by|extern|initialize|run_cmd|run_elab|run_meta|macro|macro_rules|elab|elab_rules|syntax|notation|IO|axiom|Nat|Int|Rat|Fin)\b|#eval|#print|set_option',re.M)
def code(b): b=re.sub(rb'/-.*?-/',b'',b,flags=re.S); return re.sub(rb'--.*',b'',b)
toks=collections.Counter(); per={}
for mo,p in q['new_modules'].items():
    t=sorted(set(x.group(0).decode() for x in tok.finditer(code(blob(S,p)))))
    if t: per[mo]=t; toks.update(t)
out['token_counts']=dict(toks); out['tokens']=per
json.dump(out,open(W+'out/inputs_check.json','w'),indent=1)
print(json.dumps({k:v for k,v in out.items() if k not in('tokens',)},indent=1)[:8000])
