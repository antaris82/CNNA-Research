from fractions import Fraction as Q
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")

# Four independent occupations in order: A optical, A material, B optical, B material.
states=list(product((0,1), repeat=4))
def basis(i):
    return {j:Q(j==i) for j in states}
def turn(k,x,y):
    # Solve the implicit equations directly.
    v=(2*k*x+(1-k*k)*y)/(1+k*k)
    u=x-k*(v+y)
    assert u*u+v*v == x*x+y*y
    return u,v

def exchange(z,i,j,k):
    w=z.copy()
    for a in states:
        if a[i] and not a[j]:
            b=list(a)
            b[i],b[j]=0,1
            b=tuple(b)
            w[a],w[b]=turn(k,z[a],z[b])
    return w

def evolve(z,k,a,b):
    return exchange(exchange(exchange(z,0,2,k),0,1,a),2,3,b)

def sectors(z):
    return [sum(v*v for i,v in z.items() if sum(i)==n) for n in range(5)]

def marginal(z):
    sites=list(product((0,1),repeat=2))
    return [sum(z[i+j]*z[i+l] for i in sites) for j in sites for l in sites]

def joint(z):
    return sum(v*v for j,v in z.items() if j[1] and j[3])

one=basis((1,0,0,0))
two=basis((1,0,1,0))
grid=list(map(Q,[0,1,-1,2,Q(-1,2),Q(3,5)]))
rng=Random(235)
count=0
for k,a,b in product(grid,repeat=3):
    z={i:Q(rng.randrange(-7,8),7) for i in states}
    w=evolve(z,k,a,b)
    assert sectors(z)==sectors(w)
    assert exchange(exchange(exchange(w,2,3,-b),0,1,-a),0,2,-k)==z
    assert marginal(w)==marginal(evolve(z,k,a+1,b))
    assert w==exchange(exchange(exchange(z,0,2,k),2,3,b),0,1,a)
    assert exchange(evolve(one,k,Q(),Q()),0,2,-k)==one
    assert joint(evolve(two,k,Q(1),Q(1)))==1
    assert joint(evolve(one,k,Q(1),Q(1)))==0
    z=one
    for _ in range(8):
        z=evolve(z,k,a,b)
        assert not joint(z) and sectors(z)[1]==1
        count+=1
    z=evolve(evolve(basis((0,1,0,0)),Q(1),a,Q(1)),Q(1),a,Q(1))
    assert z[(0,0,0,1)]==-2*a/(1+a*a)
print(count,'repeated single-input updates and',len(grid)**3,'full-table controls passed')

# Recheck the older additive-energy reading with material and line offsets.
def old(delta,b):
    m0=turn(Q(2),Q(),delta)[1]
    r=turn(delta,Q(1),Q())[0]
    m=turn(Q(2),Q(-3,5),m0)[1]
    rr,y=turn(m,r,b)
    assert r*r-rr*rr==y*y-b*b
    return m0,m*m-m0*m0,r*r-rr*rr
assert old(Q(1,100),Q())[:2]==(Q(-3,500),Q(88641,390625))
for delta in (Q(1,100),Q(-1,100),Q(1,10000)):
    m0,credit,debit=old(delta,Q())
    assert m0 and credit>0 and debit>0
for sign,expected in [(1,354192),(-1,365736)]:
    assert old(Q(),Q(sign,100))[1:]==(Q(144,625),Q(expected,591361))
assert Q(16,25)<Q(4,5)<1
print('offset and threshold controls passed')
