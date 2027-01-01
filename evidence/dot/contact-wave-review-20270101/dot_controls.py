from fractions import Fraction as F
from itertools import product
c,d,w=F(-3,4),F(7,32),F(7,64)
def shift(x,k): return {i+k:v for i,v in x.items()}
def combine(x,y,sign): return {i:x.get(i,0)+sign*y.get(i,0) for i in x.keys()|y.keys()}
def energy(x): return sum(t*t for t in x.values())
def K(x): return combine(shift(x,1),shift(x,-1),-1)
def defect(x): return combine(shift(x,1),shift(x,-1),1)
def sample(x,k): return x.get(2*k,0)
def step(a,b):
    y,v=c*a+d*b,c*b-2*a
    z,r=d*v,c*v
    assert y*y+z*z+w*r*r==a*a+w*b*b
    return y,z,r
def delta(a,y): return (1+c*c)*y-2*c*a
count=cycles=0
for m,a in product(range(1,65),[F(j,11) for j in range(-9,10)]):
    x={2*i:(-1)**i*a for i in range(m)}
    for k in (-19,-3,-1,0,1,3,19):
        q=shift(x,k)
        assert energy(q)==m*a*a
        assert energy(K(q))==(4*m-2)*a*a
        assert energy(defect(q))==2*a*a
        assert energy(K(q))+energy(defect(q))==4*energy(q)
        assert shift(q,-k)==x
        if k%2: assert all(sample(q,i)==0 for i in range(-11,m+12))
        if a!=0: assert energy(K(q))/energy(q)==4-F(2,m)
        count+=1
    cold,matched=F(0),F(-24,25)*a
    ledger=F(0)
    for i in range(m):
        t=sample(x,i)
        assert sample(shift(x,1),i)==sample(shift(x,-1),i)==0
        assert step(0,0)==(0,0,0)
        y,z,cold=step(t,cold)
        ym,zm,matched=step(t,matched)
        assert delta(t,y)==(c*c)**i*delta(a,c*a)
        assert 25*ym==-24*t
        if a: assert y*t<0
        ledger+=y*y+z*z
        assert ledger+w*cold*cold==(i+1)*a*a
        cycles+=1
    if a: assert cold!=0 and step(0,cold)[0]!=0
    assert sample(shift(x,1),m)==0
print("signed position and endpoint cases",count)
print("cold/matched cycles and contact ledger",cycles)
print("post-packet residual for nonzero amplitude; delayed dark, m=1, zero amplitude PASS")
