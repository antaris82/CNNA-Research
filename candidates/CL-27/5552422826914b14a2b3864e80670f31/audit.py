from pathlib import Path
import collections, json, re, sys

root=Path(sys.argv[1])
p=root/'new'
modules={'NativeRingCertificate','ThreeSevenNonsquare','NativeCompositionCore','NativeFourObstruction',
  'NativeSixPfaffian','NativeSixObstruction','NativeActualCarrier','NativeHadamardBridge','NativeCompositionObstruction'}
assert {x.stem for x in p.glob('*.lean') if x.stem not in {'Inspect','EndpointProbe','ImportGraph'}} == modules
candidate={x:(p/(x+'.lean')).read_text() for x in sorted(modules)}
bad=re.compile(r'^\s*import\s+Lean(?:\.|\s|$)|\b(?:elab|macro|partial|MetaM|TacticM|Classical|Nat|Int|Rat|Fin|sorry|admit|native_decide|cnna27_ring(?:_fast)?)\b',re.M)
scan=[]
counts={'NativeSixPfaffian':38, 'ThreeSevenNonsquare':9, 'NativeCompositionCore':6, 'NativeSixObstruction':4,'NativeHadamardBridge':3}
by_kernel=re.compile(r'(?:PolyId\.polyCheck_sound|\bfast_sound) \(ρ := PolyId\.lookup')
for mod,s in candidate.items():
    for line,txt in enumerate(s.splitlines(),1):
        m=bad.search(txt)
        assert not m,(mod,line,m[0] if m else None)
        assert txt.lstrip().startswith('set_option ') or not re.search(r'(?<![.\w\d])[0-9]+(?![\w\d])',txt),(mod,line,txt)
    n=len(by_kernel.findall(s))
    assert n==counts.get(mod,0),(mod,n)
    assert s.count('from by decide +kernel')==n,(mod,n)
    scan.append(f'{mod}\t{n}\tPASS')
(root/'source_scan.tsv').write_text('module\tnew_certificate_sites\tforbidden_source_syntax\n'+'\n'.join(scan)+'\n')

def read(mode):
    rows=[json.loads(l) for l in (root/(mode+'-constants.jsonl')).read_text().splitlines()]
    assert len({x[1] for x in rows})==len(rows)
    return rows

after=read('new')
before=read('old')
assert {x[0] for x in after}==modules
assert all(set(x[3])<= {'propext','Quot.sound'} for x in after)
def quote(s): return json.dumps(s,ensure_ascii=False)
(root/'axioms_all.tsv').write_text('module\tconstant\tpublic\ttransitive_axioms\n'+''.join(
  f'{m}\t{n}\t{str(p).lower()}\t{quote(axs)}\n' for m,n,p,axs,_,_ in after))

newpub={x[1]:x for x in after if x[2]}
oldpub={x[1]:x for x in before if x[2]}
removed={'LocalStar.CNNA27.tacticCnna27_ring','LocalStar.CNNA27.tacticCnna27_ring_fast'}
assert set(oldpub)-set(newpub)==removed,sorted(set(oldpub)-set(newpub))
assert set(newpub)-set(oldpub)=={'LocalStar.CNNA27.fastCheck','LocalStar.CNNA27.fast_sound'},sorted(set(newpub)-set(oldpub))
types=[]
for n,old in oldpub.items():
    if n in removed: continue
    new=newpub[n]
    eq=(old[4:]==new[4:])
    assert eq,(n,old[4],new[4])
    types.append(f'{n}\t{quote(old[4])}\t{quote(new[4])}\ttrue')
(root/'statement_identity.tsv').write_text('constant\told_type\tnew_type\tidentical\n'+'\n'.join(types)+'\n')
def canonical(s):
    return tuple(sorted(s))
print(f'{len(types)} public mathematical or generated declaration types identical (pretty and alpha-identical kernel Expr, including universes)')
print(f'{len(after)} production constants; all transitive axioms verified')
print(f'axiom counts: {sorted(collections.Counter(canonical(x[3]) for x in after).items())}')
print('Removed public syntax declarations only: '+', '.join(sorted(removed)))
