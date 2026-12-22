from fractions import Fraction as F
from itertools import product

def evolves(v, a, m):
    out = {}
    for j, (r,l) in v.items():
        out.setdefault(j+1, [F(0),F(0)])[0] = a*r-m*l
        out.setdefault(j-1, [F(0),F(0)])[1] = m*r+a*l
    return out

def reflect(v):
    return {-j: (-l,r) for j,(r,l) in v.items()}

def energy(u,v):
    return {j: sum(x*x for x in (*u.get(j,(0,0)),*v.get(j,(0,0))))/F(2)
            for j in u.keys()|v.keys()}

count=0
for (a,m),(c,s) in product([(F(3,5),F(4,5)),(F(4,5),F(3,5)),(F(12,13),F(5,13))],
                            [(F(1),F(0)),(F(3,5),F(4,5)),(F(5,13),F(12,13))]):
    r={1:(c,0),0:(0,s)}
    neg={1:(c,0),0:(0,-s)}
    i={-1:(0,1)}
    rr,ii=reflect(r),reflect(i)
    mu=-(1-m)*s*s
    sig2=1-m-mu*mu
    B=2+1/m
    for n in range(1,97):
        e,ne,re=energy(r,i),energy(neg,i),energy(rr,ii)
        assert e==ne and {j:e[-j] for j in re}==re
        assert sum(e.values())==1 and all(abs(j)<=n for j in e)
        x=sum(j*w for j,w in e.items())
        var=sum(j*j*w for j,w in e.items())-x*x
        y=sum(j*w for j,w in re.items())
        assert y==-x
        assert abs(x/n-mu)<=B/n
        assert abs(var/(n*n)-sig2)<=2*B/n+(B/n)**2
        assert sig2>0
        count+=8
        r,neg,i,rr,ii=(evolves(z,a,m) for z in (r,neg,i,rr,ii))
print(f"PASS {count} exact rational checks")
