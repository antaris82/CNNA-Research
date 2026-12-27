# Claude: own comparison of the E-group scoped export with all canonical rows at base 9a64d8b7 (host request 703f8a72).
import subprocess,gzip,json,hashlib,re
from pathlib import Path
W=Path('/home/claude/host270'); O=W/'out'; R='/home/claude/cnna-research'; q=json.load(open(W/'request.json')); S,B=q['source_commit'],q['base_commit']
sha=lambda b:hashlib.sha256(b).hexdigest(); g=lambda *a:subprocess.check_output(['git','-C',R,*a]); blob=lambda c,p:g('show',f'{c}:{p}')
def rows(t):
    r=[l.split('\t') for l in t.splitlines() if l.startswith('C\t')]; d={x[1]:x for x in r}; assert len(d)==len(r) and all(len(x)==12 for x in r); return d
old=rows(gzip.decompress(blob(B,'knowledge/host0206/environment.tsv.gz')).decode())
for p in g('ls-tree','-r','--name-only',B,'knowledge/integrations/').decode().split():
    if p.endswith('/environment_added.tsv'):
        n=rows(blob(B,p).decode()); assert not(n.keys()&old.keys()),p; old.update(n)
raw=(O/'environment.tsv').read_text(); E=rows(raw); mods={l.split('\t')[1] for l in raw.splitlines() if l.startswith('M\t')}
prep=json.load(open(O/'scoped/PREPARATION.json')); sel=set(prep['selected_modules']); new=set(q['new_modules']); ret=set(q['retained_modules'])
fresh={n:r for n,r in E.items() if r[3] in new}; rr={n:r for n,r in E.items() if r[3] in ret}; exp={n:r for n,r in old.items() if r[3] in ret}
ac=[l.split('\t') for l in (O/'all_constants.log').read_text().splitlines() if l[:3] in('ok\t','BAD')]; ex={l.split()[0]:int(l.split()[1]) for l in open(O/'exits.txt')}
pub={x[2] for x in ac if x[3:5]==['theorem','public'] and not x[2].startswith('_private')}; probe=(O/'endpoint_probe.log').read_text(); np=len(re.findall(r"^'.*' (?:depends on axioms|does not depend)",probe,re.M))
ao=sorted({x[2] for x in ac}-set(fresh)); known=[a for a in ao if a in old]
alias={}
for n,v in q['existing_generated_aliases'].items():
    alias[n]=dict(request_row_equals_canonical=v==old.get(n),exported_row_equals_canonical=E.get(n)==old.get(n),exported_owner=E.get(n,['']*4)[3],in_new_audit=n in {x[2] for x in ac})
ivar={}
for n,vs in q['internal_generated_owner_variants'].items():
    r=E.get(n); ivar[n]=dict(listed_modules=[v['module'] for v in vs],exported_owner=r[3] if r else None,owner_in_listed=bool(r) and r[3] in [v['module'] for v in vs],type_hash=r[6] if r else None,value_hash=r[7] if r else None,in_canonical=n in old,audit=[x for x in ac if x[2]==n])
per_ret={m:sum(r[3]==m for r in rr.values()) for m in sorted(ret)}
res=dict(request=q['id'],source_commit=S,base_commit=B,new_modules=len(new),retained_modules=len(ret),fresh=len(fresh),retained=len(rr),scoped_total=len(E),canonical_rows_at_base=len(old),canonical_expected=q['canonical_rows'],
 modules_exact=mods==sel==new|ret and {r[3] for r in fresh.values()}==new,retained_equal=rr==exp and bool(exp),per_retained=per_ret,per_retained_matches_request=per_ret==q['expected_old_rows'],per_new={m:sum(r[3]==m for r in fresh.values()) for m in q['new_modules']},
 collisions=sorted(fresh.keys()&old.keys()),old_to_new=sum(bool(set(r[10].split()+r[11].split())&fresh.keys()) for r in old.values()),audit_total=len(ac),audit_only=ao,audit_only_already_canonical=known,export_only=sorted(set(fresh)-{x[2] for x in ac}),bad_axioms=sum(x[0]!='ok' for x in ac),public_theorems=len(pub),probe_lines=np,exits=ex,warnings=len(re.findall(r'\bwarning\b',(O/'targeted_build.log').read_text(),re.I)),clean=prep['worktree_clean'] and prep['source_commit']==S,environment_sha256=sha(raw.encode()),existing_generated_aliases=alias,internal_generated_owner_variants=ivar,expected_new_rows_provisional=q['expected_new_rows_provisional'])
res['pass']=all([res['modules_exact'],res['retained_equal'],res['canonical_rows_at_base']==q['canonical_rows'],not res['collisions'],res['old_to_new']==0,not res['export_only'],ao==known,res['bad_axioms']==0,all(v==0 for v in ex.values()),res['warnings']==0,res['clean'],np==len(pub)])
json.dump(res,open(O/'comparison.json','w'),indent=2); print(json.dumps({k:v for k,v in res.items() if k not in('per_new',)},indent=1))
(O/'environment_added.tsv').write_text(raw.splitlines()[0]+'\n'+''.join('\t'.join(fresh[n])+'\n' for n in sorted(fresh)))
