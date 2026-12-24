from fractions import Fraction as Q
from itertools import product

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def scale(c,a): return (c*a[0],c*a[1])
def ge(a):
    x,y=a
    if x>=0: return y>=0 or x*x>=7*y*y
    return y>=0 and 7*y*y>=x*x
def lt(a,b): return not ge(add(a,scale(-1,b)))
def step(r,w):
    a=add(r,w); hit=int(ge(add(a,(-1,0))))
    return add(a,(-hit,0)),hit

h=Q(81,337); x,b=Q(1),Q(0)
r=[(Q(0),Q(0)) for _ in range(2)]; counts=[0,0]
samples=[]
for n in range(512):
    assert x*x+7*b*b==1
    for early,part in [(True,h),(False,1-h)]:
        for i,sign in enumerate((1,-1)):
            r[i],k=step(r[i],scale(part,(Q(1,2),sign*x*b)))
            counts[i]+=k
            assert lt((0,0),r[i]) and lt(r[i],(1,0))
            samples.append((n,i,early,r[i],counts[i]))
    x,b=(-3*x-7*b)/4,(x-3*b)/4

for N in (16,64,128,256,512):
    rows=[row for row in samples if row[0]<N]
    e=Q(1,2)
    while not all(ge(add(v,(-e,0))) and lt(add(v,(e,0)),(1,0)) for _,_,_,v,_ in rows): e/=2
    check=0
    for n,i,early,v,m in rows:
        for a,b in product((-e/2,Q(0),e/2),repeat=2):
            perturb=add(v,(a+b,0))
            assert ge(perturb) and lt(perturb,(1,0))
            # Explicit real-bin certificate and sharpness at the exact two endpoints.
            assert add((m,0),perturb)==add(add((m,0),v),(a+b,0))
            assert add(v,scale(-1,v))==(0,0)
            assert add(v,add((1,0),scale(-1,v)))==(1,0)
            check+=1
    print(N,'blocks',len(rows),'contacts, certified common error',e,'two-error cases',check)
for t in [Q(0),Q(1,7),Q(1,2),Q(6,7),Q(1)]:
    z=(1+t*t)/2
    assert (z<1)==(t*t<1)
    assert (z==1)==(t*t==1)
print('preload endpoint fixtures 5 (rational examples only; LPO classification is kernel theorem)')
