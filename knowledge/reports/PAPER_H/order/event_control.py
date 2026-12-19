"""Finite two-write and ordered-support controls. Uses Python 3 standard library."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")


def write(x,b):
    v=list(x)
    v[b],v[2+b]=v[2+b],v[b]
    return tuple(v)


def energy(x):
    return tuple(2*t*t for t in x[2:])


def select(weights,cut):
    total=sum(weights)
    accum=0
    for i,w in enumerate(weights):
        accum+=w
        if cut*total<accum:
            return i
    raise ValueError


vectors=0
for x in product(range(-2,3), repeat=4):
    assert write(write(x,0),1)==write(write(x,1),0)
    if x[2:]==(0,0):
        a,b=x[:2]
        assert energy(write(x,0))==(2*a*a,0)
        assert energy(write(x,1))==(0,2*b*b)
        assert energy(write(write(x,0),1))==(2*a*a,2*b*b)
    vectors+=1
matches=0
for weights in product(range(4),repeat=4):
    total=sum(weights)
    if not total:
        continue
    for k in range(5):
        m=2**k
        winners=[]
        for i in range(m):
            cut=Q(i,m)
            j=select(weights,cut)
            assert weights[j]>0
            winners.append(j)
            for s in range(4):
                for t in range(s+1,5):
                    coarse=weights[:s]+(sum(weights[s:t]),)+weights[t:]
                    mapped=j if j<s else (s if j<t else j-(t-s)+1)
                    assert select(coarse,cut)==mapped
                    matches+=1
        for s in range(4):
            for t in range(s+1,5):
                count=sum(s<=j<t for j in winners)
                assert abs(Q(m*sum(weights[s:t]),total)-count)<1
cuts=0
for m in range(2,41):
    for i in range(m):
        cut=Q(i,m)
        first=select([1,1],cut)
        for k in range(1,9):
            terms=2**k
            unit=Q(1,2**terms)
            coarse=select([unit,1-unit],cut) if first==0 else select([1-unit,unit],cut)
            if coarse!=first:
                break
        else:
            assert i==0
        cuts+=1
print(f"PASS: {vectors} packet-coordinate checks, {matches} merger tests, {cuts} dyadic restart probes")
