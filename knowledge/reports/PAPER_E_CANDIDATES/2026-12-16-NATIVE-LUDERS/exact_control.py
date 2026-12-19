from fractions import Fraction as Q
from itertools import product
import json

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def matvec(A,x):
    return tuple(dot(row,x) for row in A)

def read(x,A):
    return dot(x,matvec(A,x))

n=dict(circle=0, conditional=0, regional=0, instrument=0, grid_runs=0, grid_steps=0, collisions=0, prefix=0)
for i in range(-40,41):
    for j in range(1,31):
        t=Q(i,j); u=1/(1+t*t); a=2*t*u; b=(1-t*t)*u
        assert a*a+b*b==1 and (a==0)==(t==0) and (a*a>0)==(t!=0)
        n['circle']+=1
        x=(a,b); v=(a,Q(0)); w=(Q(0),b)
        for A in [((Q(2),Q(1)),(Q(1),Q(3))),((Q(0),Q(1)),(Q(1),Q(0))),((Q(3),Q(0)),(Q(0),Q(-2)))]:
            if a:
                assert read(v,A)/dot(v,v)==A[0][0]
                n['conditional']+=1
            if b:
                assert read(w,A)/dot(w,w)==A[1][1]
                n['conditional']+=1
            if A[0][1]==A[1][0]==0:
                assert read(x,A)==read(v,A)+read(w,A)
                n['regional']+=1
        assert (a*a==0)==(v==(0,0))
for x in product(range(-4,5),repeat=3):
    x=tuple(map(Q,x)); e=dot(x,x)
    if not e: continue
    A=((Q(3),Q(1),Q(2)),(Q(1),Q(4),Q(0)),(Q(2),Q(0),Q(5)))
    vs=tuple(tuple(x[j] if j==i else Q(0) for j in range(3)) for i in range(3))
    es=tuple(dot(v,v) for v in vs)
    assert sum(es)==e
    assert sum(read(v,A) for v in vs)/e==sum((ev/e)*(read(v,A)/ev) for ev,v in zip(es,vs) if ev)
    n['instrument']+=1
for q in range(1,41):
    for m in range(q+1):
        for j in range(q):
            r=Q(2*j+1,2*q); s=1-r; r0,s0=r,s; c=d=0
            for _ in range(q):
                x,y=r+Q(m,q),s+Q(q-m,q)
                i,k=x//1,y//1; r,s=x-i,y-k; c+=i; d+=k
                assert i+k==1 and 0<r<1 and 0<s<1 and r+s==1
                n['grid_steps']+=1
            assert (c,d)==(m,q-m) and (r,s)==(r0,s0)
            n['grid_runs']+=1
        if 0<m<q:
            r=1-Q(m,q); s=1-r
            assert (r+Q(m,q),s+Q(q-m,q))==(1,1)
            n['collisions']+=1
for bound in range(1,101):
    bits0=[0]*(bound+2); bits1=bits0.copy(); bits1[bound+1]=1
    assert bits0[:bound+1]==bits1[:bound+1]
    t=Q(1,2**(bound+1)); a=2*t/(1+t*t)
    assert a*a>0
    n['prefix']+=1
assert Q(3,5)**2==Q(9,25) and Q(4,5)**2==Q(16,25)
print(json.dumps(n,sort_keys=True))
