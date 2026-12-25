from fractions import Fraction as F
from itertools import product
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
def norm(x):return sum((v*v for v in x),F(0))
def diff(x,y):return tuple(a-b for a,b in zip(x,y))
for r,u,t in product(range(-7,8), repeat=3):
    ck(((r+u)-(r+u))-((r+u)-(r+u+t))==t)
    ck(((r+u)-u)-(u-(r+u+t))==t+2*r)
for z,x,y in product([F(i,5) for i in range(-10,11)],[F(i,3) for i in range(-5,6)],[F(i,4) for i in range(-6,7)]):
    ck(z*x*x+(z*x-(1+z)*y)**2==z*(1+z)*(x-y)**2+(1+z)*y*y)
    ck(z*x*x<=z*(1+z)*(x-y)**2+(1+z)*y*y)
# finite-dimensional fixtures of the Hilbert-space identity and robust bounds:
# rotation preserves full squared distance; output projection keeps first two coordinates.
vecs=[tuple(map(F,a)) for a in product(range(-1,2),repeat=3)]
for x,y,(a,b),cut,z in product(vecs,vecs,[(F(3,5),F(4,5)),(F(4,5),F(3,5))],range(4),(F(1,2),F(1),F(3,2))):
    def U(v):return (a*v[0]-b*v[1],b*v[0]+a*v[1],v[2])
    d=diff(x,y); du=diff(U(x),U(y)); retained=norm(d[:cut]); hidden=norm(d[cut:])
    proj=norm(du[:2]); quiet=norm(U(y)[:2]); signal=norm(U(x)[:2])
    ck(retained+hidden==proj+norm(du[2:]))
    ck(z*signal<=z*(1+z)*norm(d)+(1+z)*quiet)
    if quiet==0:ck(signal<=norm(d))
    # arbitrary positive threshold squared, allowance e chosen at or above the required deficit
    for R in (F(0),F(1),F(4)):
        error=max(F(0),retained+2*R-proj)
        ck(2*R<=hidden+error)
print('exact rational controls:',checks)
print('Polynomial identities, projected pair distance, approximate budget and finite-band comparison.')
