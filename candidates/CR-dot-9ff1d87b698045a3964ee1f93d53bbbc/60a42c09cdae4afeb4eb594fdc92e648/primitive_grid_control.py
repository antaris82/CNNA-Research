import importlib.util
import sys
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path

p = Path(sys.argv[1])
spec = importlib.util.spec_from_file_location("register_control", p)
m = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = m
spec.loader.exec_module(m)
m.W = 4

def entries(x):
    yield from x.root
    yield from x.read
    for mat in x.step:
        for row in mat:
            yield from row

def project(x, a, q):
    return m.place(m.project(m.restrict(x, a, q)), a)

eta = m.place(m.Machine(tuple(((Q(1,2), Q(k)), (Q(0), Q(0))) for k in (1,-1)),
                         (Q(0),Q(1)), (Q(1),Q(0))), ())
ab = project(project(eta,(0,),3),(),2)
ba = project(project(eta,(),2),(0,),3)
ops = [((),2), ((0,),3), ((),3), ((0,),4), ((1,0),2)]
S = {2,3,4}
allowed = {Q(0), *(Q(1,z) for z in S)}
B = lcm(*(list(S)+[v.denominator for a in (ab,ba) for v in entries(a)]
                            + [i*j-a for i in S for j in S for a in range(j+1)]))

def clear(x,e):
    assert pow(B,e,x.denominator)==0

counts = [0,0,0]
def run(x,y,k,n,e):
    for a in (x,y):
        counts[0] += 1
        assert len(a.root)<=n
        for i in range(len(a.root)):
            rates = {b[i][i] for b in a.step}
            assert rates <= allowed and len(rates-{Q(0)})<=1
        for v in entries(a):
            clear(v,e)
            counts[1] += 1
    for addr in product(range(4),repeat=2):
        u=x.value(addr)-y.value(addr)
        clear(u,4*e)
        counts[2] += 1
    if k:
        for a,q in ops:
            run(m.reflect(project(x,a,q),x), m.reflect(project(y,a,q),y),
                k-1,2*n+3,(n+5)*(e+2))
run(ab,ba,3,max(len(ab.root),len(ba.root)),1)
print("bank instances, coefficient checks, raw read checks:", *counts)
print("common clearing base:", B)
print("Finite reference controls only; no native Lean grid certificate.")
