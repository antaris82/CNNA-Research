import json, csv, gzip, hashlib, sys, os, collections
Z='/home/claude/hist/x/CNNA_3.0206r_NativeReconciled'; R='/home/claude/cnna-research'; G='/home/claude/hist/reg'
def tsv(p): return list(csv.DictReader(open(p,newline=''),delimiter='\t'))
def sha(p):
    h=hashlib.sha256(); h.update(open(p,'rb').read()); return h.hexdigest()
regs={n:json.load(open(f'{G}/{n}/RESEARCH_REGISTRY.json')) for n in ['root','r0203','r0204','r0206']}
mods={n:{m['m']:m for m in regs[n]['modules']} for n in regs}
print('modules per registry', {n:len(v) for n,v in mods.items()})
# env export (repo)
env={}
with gzip.open(f'{R}/knowledge/host0206/environment.tsv.gz','rt') as f:
    next(f)
    for line in f:
        r=line.rstrip('\n').split('\t')
        if len(r)>=8 and r[0]!='M': env[r[1]]=r
print('env constants', len(env))
envmods=set()
with gzip.open(f'{R}/knowledge/host0206/environment.tsv.gz','rt') as f:
    for line in f:
        if line.startswith('M\t'): envmods.add(line.split('\t')[1])
print('=== A. module renames (MODULE_NAME_MIGRATION.tsv, 0203r)')
bad=0
for r in tsv(f'{Z}/CONSOLIDATION/MODULE_NAME_MIGRATION.tsv'):
    o,n=r['old_module'],r['new_module']
    ro=mods['root'].get(o); rn=mods['r0203'].get(n)
    old_reg=None
    if ro:
        old_reg=ro.get('current_source_sha256_0199r') or ro.get('source_sha256_rev31')
    new_reg=rn.get('current_source_sha256_0203r') if rn else None
    rp=f"{R}/{r['new_path']}"; cur=sha(rp) if os.path.exists(rp) else None
    ok_old = old_reg==r['old_sha256']; ok_new = new_reg==r['new_sha256']
    rn_flag = (o==n) or (o not in mods['r0203'] and n in mods['r0203'])
    st=[ 'old_reg='+('OK' if ok_old else f'MISMATCH({str(old_reg)[:8]})'), 'new_reg='+('OK' if ok_new else f'MISMATCH({str(new_reg)[:8]})'),
         'repo_now='+('same' if cur==r['new_sha256'] else ('changed' if cur else 'absent')), 'oldid_gone' if rn_flag else 'OLDID_PRESENT',
         'in_env' if n in envmods else 'NOT_IN_ENV']
    if not (ok_old and ok_new and rn_flag and n in envmods): bad+=1
    print(f"{r['kind']:22} {o} -> {n}: "+' '.join(st))
print('A anomalies', bad)
print('=== B. 0201R renames (docs/MODULE_RENAMES.tsv) vs root registry')
for r in tsv(f'{Z}/docs/MODULE_RENAMES.tsv'):
    o,n=r['old_module'],r['new_module']
    print(o,'->',n,'| root has old:',o in mods['root'],'new:',n in mods['root'],'| r0206 old:',o in mods['r0206'],'new:',n in mods['r0206'],'| env new:',n in envmods,'old:',o in envmods)
print('=== C. declaration renames 0204r (ACTUAL.tsv) vs repo HOST_0206 env')
act=tsv(f'{Z}/RECOVERY_EVIDENCE/HOST_0204r/DECLARATION_RENAMES_ACTUAL.tsv')
exp=tsv(f'{Z}/CONSOLIDATION/RELEASE_0204/DECLARATION_RENAMES_EXPECTED.tsv')
print('rows actual',len(act),'expected',len(exp), 'status counts', collections.Counter(r['status'] for r in act))
pe={(r.get('old_declaration'),r.get('expected_new_declaration')) for r in exp}; pa={(r['old_declaration'],r['expected_new_declaration']) for r in act}
print('expected==actual pairs', pe==pa, 'registry map == actual', dict(regs['r0206']['declaration_renames_0204r']['renames'])=={a:b for a,b in pa})
c=collections.Counter()
for r in act:
    o,n=r['old_declaration'],r['expected_new_declaration']; e=env.get(n)
    if e is None: c['new_missing']+=1; continue
    c['new_present']+=1
    c['old_absent' if o not in env else 'OLD_PRESENT']+=1
    c['owner_ok' if e[3]==r['actual_owner'] else 'OWNER_DIFF']+=1
    c['hash_ok' if (e[6]==r['type_hash'] and e[7]==r['value_hash']) else 'HASH_DIFF']+=1
    c['kind '+r['kind']]+=1
print(dict(c))
priv=[r for r in act if '_private' in r['old_declaration'] or '_private' in r['expected_new_declaration']]
print('private rows in map', len(priv))
# private constants of renamed modules in env
ren_new=[r['new_module'] for r in tsv(f'{Z}/CONSOLIDATION/MODULE_NAME_MIGRATION.tsv') if r['old_module']!=r['new_module']]
pc=collections.Counter(e[3] for k,e in env.items() if k.startswith('_private.') and e[3] in ren_new)
print('private constants in env for renamed modules', dict(pc))
print('=== D. REGISTRATION_DELTA 0206 vs repo env and registries')
dl=tsv(f'{Z}/PHASE_III/Phase3_0206/REGISTRATION_DELTA.tsv'); c=collections.Counter()
for r in dl:
    e=env.get(r['declaration'])
    c['present' if e else 'MISSING']+=1
    if e: c['module_ok' if e[3]==r['module'] else 'MODULE_DIFF']+=1
    p=f"{R}/{r['source']}"; c['src_same' if os.path.exists(p) and sha(p)==r['sha256'] else ('src_changed' if os.path.exists(p) else 'src_absent')]+=1
print(len(dl), dict(c), collections.Counter(r['status'] for r in dl))
add=set(mods['r0206'])-set(mods['r0204']); rem=set(mods['r0204'])-set(mods['r0206'])
print('r0204->r0206 modules added',sorted(add),'removed',sorted(rem))
print('delta modules', sorted({r['module'] for r in dl}))
print('=== E. completeness of declaration map per renamed module')
dmap={r['old_declaration']:r['expected_new_declaration'] for r in act}
pairs=[(r['old_module'],r['new_module']) for r in tsv(f'{Z}/CONSOLIDATION/MODULE_NAME_MIGRATION.tsv') if r['old_module']!=r['new_module']]
ex=mods['root'][pairs[0][0]]['decl']; print('decl field sample', type(ex), json.dumps(ex)[:300])
tot=collections.Counter()
for o,n in pairs:
    old=mods['root'][o]['decl']; old=[d['n'] if isinstance(d,dict) and 'n' in d else (d if isinstance(d,str) else json.dumps(d)) for d in old] if isinstance(old,list) else old
    newc={k for k,e in env.items() if e[3]==n}
    pub=[k for k in newc if not k.startswith('_private.')]; prv=[k for k in newc if k.startswith('_private.')]
    mapped_new={dmap[d] for d in dmap if dmap[d] in newc}
    unchanged=[k for k in pub if k not in mapped_new]
    # private: mapped explicitly?
    prv_mapped=[k for k in prv if k in mapped_new]
    print(f"{o} -> {n}: env pub={len(pub)} priv={len(prv)} | via map pub={len([k for k in pub if k in mapped_new])} priv={len(prv_mapped)} | pub unchanged-name={len(unchanged)} | old registry decl entries={len(old) if isinstance(old,list) else old}")
    if isinstance(old,list):
        oldset=set(old); 
        miss=[d for d in oldset if d not in dmap and d not in env]
        print('   old decl names neither mapped nor still present:', len(miss), miss[:5])
