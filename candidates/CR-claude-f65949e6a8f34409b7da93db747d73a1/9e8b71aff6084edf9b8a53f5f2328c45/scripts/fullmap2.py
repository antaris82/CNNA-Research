import json,csv,gzip,collections
Z='/home/claude/hist/x/CNNA_3.0206r_NativeReconciled'; R='/home/claude/cnna-research'
def load(lines):
    e={}
    for line in lines:
        r=line.rstrip('\n').split('\t')
        if len(r)>=12 and r[0]=='C': e[r[1]]=r
    return e
old=load(open(f'{Z}/CURRENT_RELEASE_EVIDENCE/environment.tsv')); new=load(gzip.open(f'{R}/knowledge/host0206/environment.tsv.gz','rt'))
dmap={r['old_declaration']:r['expected_new_declaration'] for r in csv.DictReader(open(f'{Z}/RECOVERY_EVIDENCE/HOST_0204r/DECLARATION_RENAMES_ACTUAL.tsv'),delimiter='\t')}
pairs=[(r['old_module'],r['new_module']) for r in csv.DictReader(open(f'{Z}/CONSOLIDATION/MODULE_NAME_MIGRATION.tsv'),delimiter='\t') if r['old_module']!=r['new_module']]
pairs.sort(key=lambda p:-len(p[0]))
def ren(k):
    for o,n in pairs:
        k=k.replace(o,n).replace(o.replace('.','_'),n.replace('.','_'))
    return k
# agreement with 0204r map
dis=[k for k,v in dmap.items() if ren(k)!=v]; print('0204r map entries reproduced by rule:', len(dmap)-len(dis),'/',len(dmap))
oldm={o for o,_ in pairs}; newm={n for _,n in pairs}
rows=[]; c=collections.Counter(); targets=set()
for k,v in old.items():
    if v[3] not in oldm: continue
    t=ren(k); n=dict(pairs)[v[3]]
    if t not in new or new[t][3]!=n: c['UNRESOLVED']+=1; continue
    targets.add(t); w=new[t]
    c['resolved']+=1
    dep_eq=all(set(ren(x) for x in v[i].split(',') if x)==set(x for x in w[i].split(',') if x) for i in (8,9,10,11))
    he=(v[6]==w[6] and v[7]==w[7]); renamed_refs=any(ren(x)!=x for i in (8,9,10,11) for x in v[i].split(',') if x) or ren(k)!=k
    c['deps_equal_mod_renaming' if dep_eq else 'DEPS_DIFF']+=1
    c['hash_equal' if he else ('hash_diff_with_renamed_refs' if renamed_refs else 'HASH_DIFF_NO_RENAME')]+=1
    c['kind_eq' if v[2]==w[2] else 'KIND_DIFF']+=1; c['lp_eq' if v[5]==w[5] else 'LP_DIFF']+=1
    rows.append((v[3],n,k,t,v[2],int(v[6]==w[6]),int(v[7]==w[7]),int(dep_eq)))
newonly=[k for k,w in new.items() if w[3] in newm and k not in targets]
c['new_only']=len(newonly)
# other modules: did any constant outside renamed modules change name/deps because of the renames?
print(dict(c))
with open('/home/claude/histchk/FULL_DECLARATION_MAP_0200_to_0206.tsv','w') as f:
    f.write('old_module\tnew_module\told_declaration\tnew_declaration\tkind\ttype_hash_equal\tvalue_hash_equal\tdeps_equal_mod_renaming\n')
    for r in sorted(rows): f.write('\t'.join(map(str,r))+'\n')
print('rows written', len(rows))
