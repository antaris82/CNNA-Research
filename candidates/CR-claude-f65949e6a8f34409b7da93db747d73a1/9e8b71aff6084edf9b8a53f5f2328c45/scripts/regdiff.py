import json,collections,csv
G='/home/claude/hist/reg'; Z='/home/claude/hist/x/CNNA_3.0206r_NativeReconciled'
a=json.load(open(f'{G}/r0204/RESEARCH_REGISTRY.json')); b=json.load(open(f'{G}/r0206/RESEARCH_REGISTRY.json'))
ka,kb=set(a),set(b); print('keys added',sorted(kb-ka),'removed',sorted(ka-kb))
chg=[k for k in ka&kb if a[k]!=b[k]]; print('top-level keys changed', sorted(chg))
ma={m['m']:m for m in a['modules']}; mb={m['m']:m for m in b['modules']}
fc=collections.Counter(); ex=[]
for k in ma.keys()&mb.keys():
    if ma[k]!=mb[k]:
        for f in set(ma[k])|set(mb[k]):
            if ma[k].get(f)!=mb[k].get(f): fc[f]+=1; ex.append((k,f))
print('existing modules changed', len({k for k,_ in ex}), dict(fc)); print(ex[:5])
for k in sorted(chg):
    if k=='modules': continue
    va,vb=a[k],b[k]
    if isinstance(va,dict) and isinstance(vb,dict):
        print(' ',k,'subkeys added',sorted(set(vb)-set(va))[:12],'removed',sorted(set(va)-set(vb))[:5],'changed',sorted(x for x in set(va)&set(vb) if va[x]!=vb[x])[:12])
    else: print(' ',k,type(va).__name__,len(va) if hasattr(va,'__len__') else '', '->', len(vb) if hasattr(vb,'__len__') else '')
for k in sorted(kb-ka): print('NEW',k, json.dumps(b[k])[:700])
import hashlib,os
add=sorted(set(b['satzindex'])-set(a['satzindex']))
dl=list(csv.DictReader(open(f'{Z}/PHASE_III/Phase3_0206/REGISTRATION_DELTA.tsv'),delimiter='\t'))
dn={r['declaration'] for r in dl}
print('satzindex additions',len(add),'delta decls',len(dn),'delta subset of additions',dn<=set(add),'additions not in delta',sorted(set(add)-dn)[:10])
pk=[(x,a['praemissen_klassen'][x],b['praemissen_klassen'][x]) for x in a['praemissen_klassen'] if a['praemissen_klassen'][x]!=b['praemissen_klassen'][x]]
print('premise classes changed',len(pk), 'example', json.dumps(pk[0])[:400])
for m in sorted(set(mb)-set(ma)):
    r=mb[m]; p='/home/claude/cnna-research/'+r['p']; s=hashlib.sha256(open(p,'rb').read()).hexdigest() if os.path.exists(p) else None
    regsha=[v for k,v in r.items() if 'sha256' in k]
    print(m, r['p'], 'repo sha in record:', s in regsha, 'decl', r.get('decl'))
