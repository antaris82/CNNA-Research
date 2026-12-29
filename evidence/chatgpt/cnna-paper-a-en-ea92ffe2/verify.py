from pathlib import Path
from collections import Counter
import os,re,sys

if not __debug__: raise RuntimeError("Run without -O")
audit=Path(__file__).resolve().parent/'audit'
fresh=Path(sys.argv[1]) if len(sys.argv)>1 else audit

def profiles(path):
    data=path.read_text().splitlines()
    out={}
    for s in data[:-1]:
        ref,key,ax=s.split(' | ')
        name,num=key.rsplit(' @',1)
        assert name not in out
        assert ax in ['[]','[propext]','[Quot.sound]','[propext, Quot.sound]']
        out[name]=(ref.split(':')[0],int(num),ax)
    assert data[-1]==f'TOTAL {len(out)}'
    return out

whole={}
for k,m0,r0,n0,m,r,n in [('native',191,326,706,197,344,769),('supplement',7,25,44,9,43,75)]:
    old=profiles(audit/f'base-{k}.log')
    now=profiles(fresh/f'{k}.log')
    assert now==profiles(audit/f'{k}.log')
    assert len(now)==n and len(old)==n0 and all(now[x]==v for x,v in old.items())
    t=set((audit/f'{k}-targets.tsv').read_text().splitlines())
    t0=set((audit/f'base-{k}.tsv').read_text().splitlines())
    assert len(t0)==r0 and len(t)==r and t0<=t
    assert len(set(s.split()[0] for s in t))==m
    assert len(set(s.split()[0] for s in t0))==m0
    assert not whole.keys() & now.keys()
    whole.update(now)
    print(f'PASS {k}: {m} modules, {r} ranges, {n} declarations, {n0} preceding names/positions/profiles retained')
    print(Counter(x[2] for x in now.values()))
mods=(audit/'modules.txt').read_text().splitlines()
assert {x.split()[0] for x in (audit/'native-targets.tsv').read_text().splitlines()}==set(mods)
assert (fresh/'kernel.log').read_text()==''.join(f'{m}: exit 0\nreplaying {m}\n' for m in mods)+'PASS 197 native modules\n'
for name in set(s.split()[0] for s in t):
    text=(fresh/(name+'.log')).read_text()
    assert f'replaying {name}\nPASS {name}\n' in text
prints=(fresh/'NewAxioms.log').read_text().splitlines()
assert len(prints)==31
for s in prints:
    match=re.fullmatch("'(.+)' depends on axioms: (.*)",s)
    assert match and whole[match[1]][-1]==match[2]
assert set(s.split("'")[1] for s in prints)==now.keys()-old.keys()
print('PASS replay, 197 + 9 modules, separate #print axioms and collectAxioms agree on all 31 new names')
print(f'PASS {len(whole)} distinct declarations',Counter(x[2] for x in whole.values()))
