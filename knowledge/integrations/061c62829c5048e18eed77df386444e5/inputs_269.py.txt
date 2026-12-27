# Claude: input check for host request d40d2a5a plus addendum e67107fa.
import json,hashlib,subprocess,re
W='/home/claude/host269/'; R='/home/claude/cc-notes'
q=json.load(open(W+'request.json')); a=json.load(open(W+'addendum.json')); S,B=q['source_commit'],q['base_commit']
g=lambda *x:subprocess.check_output(['git','-C',R,*x]); blob=lambda c,p:g('show',f'{c}:{p}'); sha=lambda b:hashlib.sha256(b).hexdigest()
assert g('rev-parse',S+'^{tree}').decode().strip()==q['source_tree'] and g('rev-parse',S+'^').decode().strip()==B
pins={**q['input_sha256'],**a['additional_retained_source_sha256']}
def at(p):
    for c in (S,B,'origin/main'):
        try: return blob(c,p)
        except subprocess.CalledProcessError: pass
bad=[p for p,h in pins.items() if at(p) is None or sha(at(p))!=h]; print('pins',len(pins),'bad',bad)
for k,v in q['acceptances'].items(): assert sha(at(v['path']))==v['sha256'],k
print('acceptances ok'); ch=g('diff','--name-status',B,S).decode().split('\n')[:-1]
new=set(q['new_modules'].values()); print('changed',len(ch),'unexpected',[c for c in ch if c.split('\t')[1] not in new|{'lakefile.toml','tools/export/ExportDeps_All.lean'}])
# each new body must equal some accepted-candidate file up to import lines
strip=lambda b:re.sub(rb'^import .*$',b'',b,flags=re.M).strip()
import collections; idx=collections.defaultdict(list)
for p in g('ls-tree','-r','--name-only',S,'candidates/').decode().split('\n'):
    if p.endswith('.lean'): idx[p.split('/')[-1]].append(p)
hdr={}
miss=[]
def cid(p): return p.split('/')[1]
man={}
for k,d in q['candidate_digests'].items():
    for p in g('ls-tree','-r','--name-only',S,f'candidates/{k}/').decode().split('\n'):
        if p.endswith('.json') and sha(blob(S,p))==d: man[k]=p
print('manifests',man)
allowed=set()
for k,p in man.items():
    root=p.rsplit('/',1)[0]; allowed|={x for x in g('ls-tree','-r','--name-only',S,root+'/').decode().split('\n') if x.endswith('.lean')}
al=[strip(blob(S,p)) for p in allowed]; als=set(al)
for m,p in q['new_modules'].items():
    if strip(blob(S,p)) not in als: miss.append(m)
print('accepted lean files',len(allowed),'new modules without identical accepted body',miss)
tok=re.compile(rb'\b(sorry|native_decide|Classical|Mathlib|admit|unsafe|implemented_by|extern)\b|^\s*axiom\b|\b(Nat|Int|Rat|Fin)\b',re.M)
def code(b): b=re.sub(rb'/-.*?-/',b'',b,flags=re.S); return re.sub(rb'--.*',b'',b)
print('tokens',{m:set(x.group(0) for x in tok.finditer(code(blob(S,p)))) for m,p in q['new_modules'].items() if tok.search(code(blob(S,p)))})
lk=lambda c:set(re.findall(r'"([\w.]+)"',blob(c,'lakefile.toml').decode())); print('lake added',len(lk(S)-lk(B)),lk(S)-lk(B)==set(q['new_modules']),'removed',lk(B)-lk(S))
ex=lambda c:set(re.findall(r'^import (\S+)$',blob(c,'tools/export/ExportDeps_All.lean').decode(),re.M)); print('export added',ex(S)-ex(B)==set(q['new_modules']),'removed',ex(B)-ex(S))
open(W+'new.txt','w').write('\n'.join(q['new_modules'])+'\n'); ret=sorted({**q['retained_modules'],**a['additional_retained_modules']}); open(W+'retained.txt','w').write('\n'.join(ret)+'\n'); print('retained',len(ret))
