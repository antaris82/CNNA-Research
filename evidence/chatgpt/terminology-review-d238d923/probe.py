"""Exact editorial counterchecks and isolated negative fixtures. No Lean call."""
import csv, json, re, sys, itertools
from fractions import Fraction as Q
from pathlib import Path
assert __debug__
folder=Path(__file__).resolve().parent
root=folder.parents[2]
sys.path.insert(0,str(folder))
import glossary
logs={b['paper']:b for b in json.loads((folder/'BUILD.json').read_text())}
texts={k:(root/b['path']).read_text()for k,b in logs.items()}
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def J(x):
    a,b,c,d=x
    return -b,a,-d,c
def h(x,y):
    return dot(x,y),dot(J(x),y)
def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c
units=[tuple(int(i==j) for j in range(4)) for i in range(4)]
for x,y in itertools.product(units,repeat=2):
    assert J(J(x))==tuple(-a for a in x)
    assert h(J(x),y)==mul((0,-1),h(x,y))
    assert h(x,J(y))==mul((0,1),h(x,y))
# Squared normalizations of B,F supply the rational denominator 4.
A,B,F=units[0],(1,0,1,0),(1,0,0,1)
a,b=mul(mul(h(A,B),h(B,F)),h(F,A))
z=Q(a,4),Q(b,4)
assert z==(Q(1,4),Q(1,4)) and dot(z,z)==Q(1,8)
assert mul(mul(h(A,F),h(F,B)),h(B,A))==(1,-1)
def g(t):return Q(1,t) if t%2 else 0
assert g(1)+g(3)==Q(4,3)
lam=Q(3,4)/6
assert lam*(1-lam)==Q(7,64) and 2*lam-1==Q(-3,4)
assert 2*Q(3,4)**2-1==Q(1,8)
a,b=Q(3,5),Q(4,5)
for d in [0,b]:
    f=-a*b*d-b**4-a
    assert f*f>a*a/2
    assert ((d*d-b**6)>0)==(d==b)
assert (0-b**6)<0
assert (Q(1,4)+Q(9,4))//1==2
for a in [Q(-1,2),Q(0),Q(1,3),Q(1),Q(3,2)]:
    b=1-a
    assert (2*a+5*b)**2+a*b*(2-5)**2==4*a+25*b
assert 'g(u,v)+i' in texts['C.1'] and 'g(Ju,v)' in texts['C.1']
assert 'threshold' in texts['F.1'] and 'input-dependent control' in texts['D.2']
assert r'\Delta E_2(d)=d^2-\beta^6' in texts['E.2']
print('C.1 paired J, orientation and array. A.2 angle. E.2 debit signs and subtraction. H.1 affine identity. OK')
def unique(data):
    corpus={k:'\n'.join(glossary.clean(l)for l in t.splitlines()).casefold() for k,t in data.items()}
    for item in csv.DictReader((folder/'KONTEXT.tsv').open(),delimiter='\t',quoting=csv.QUOTE_NONE):
        frag=item['unique_fragment'].casefold()
        if sum(t.count(frag) for t in corpus.values())!=1:return False
    return True
assert unique(texts)
for k,i in [('A.1',955),('E.2',120),('C.1',364),('F.1',121),('D.2',1026),('B.1',239)]:
    mutation=dict(texts)
    mutation['Y.1']+='\n'+texts[k].splitlines()[i-1]+'\n'
    assert not unique(mutation),(k,i)
print('six copied introductions rejected without checking manuscript hashes')
