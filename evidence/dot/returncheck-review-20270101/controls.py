from fractions import Fraction as F
from itertools import product
c,d,w=F(-3,4),F(7,32),F(7,64)
def evolve(q):
    a,b,e,ys,zs=q
    return c*b,e,c*a,[d*a]+ys,[d*b]+zs
def join(q,r): return tuple(q[i]+r[i] for i in range(3))+(list(map(sum,zip(q[3],r[3]))),list(map(sum,zip(q[4],r[4]))))
def energy(q): return w*sum(t*t for t in q[:3])+sum(t*t for t in q[3]+q[4])
n=0
for x,t in product([F(j,11) for j in range(-9,10)],[F(j,7) for j in range(-8,9)]):
    q=(0,0,-2*x,[c*x],[F(0)])
    r=(0,t,0,[F(0)],[F(0)])
    s=join(q,r)
    for k in range(30):
        assert s==join(q,r)
        assert all(q[i]*r[i]==0 for i in range(3))
        for i in (3,4):
            assert all(a*b==0 for a,b in zip(q[i],r[i]))
            assert sum(a*a for a in s[i])==sum(a*a for a in q[i])+sum(a*a for a in r[i])
        assert energy(s)==x*x+w*t*t
        q,r,s=evolve(q),evolve(r),evolve(s)
        n+=1
print("finite no-interference controls",n)
n=0
for k,l,z in product([F(j,7) for j in range(-4,5) if j],[F(j,11) for j in range(-4,5) if j],[F(j,5) for j in range(-4,5)]):
    x,y=l*z,-k*z
    assert k*x+l*y==0
    assert (x!=0)==(y!=0)
    n+=1
print("dark common outlet nonzero coupling checks",n)
