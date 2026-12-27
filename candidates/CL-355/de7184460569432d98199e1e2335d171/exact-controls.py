from itertools import product
from fractions import Fraction as F
from collections import Counter
n=Counter()
def check(k,x):
    assert x,k
    n[k]+=1
Q=list(product((0,1),repeat=3)); V=list(product((0,1),repeat=2))
one=(0,0,0); minus=(0,0,1)
def mul(q,r):
    a,b,c=q;d,e,f=r
    return a^d,b^e,c^f^(b&d)^(a&d)^(b&e)
def inv(q):return next(r for r in Q if mul(q,r)==one)
def vmul(q,r):return q[0]^r[0],q[1]^r[1]
def conj(q,x):return mul(mul(q,x),inv(q))
for q,r,s in product(Q,repeat=3):
    check('Q8 associative',mul(mul(q,r),s)==mul(q,mul(r,s)))
for q,r in product(Q,repeat=2):
    check('visible hom',mul(q,r)[:2]==vmul(q,r))
    check('conjugation kernel',all(conj(q,x)==conj(r,x) for x in Q)==(q[:2]==r[:2]))
for q in Q:
    check('center and square',mul(q,q)==(one if q[:2]==(0,0) else minus))
    check('left sign on unit',mul(q,one)!=mul(mul(minus,q),one))
for cs in product((0,1),repeat=4):
    section={v:(*v,c) for v,c in zip(V,cs)}
    check('no multiplication preserving section',any(mul(section[a],section[b])!=section[vmul(a,b)] for a,b in product(V,repeat=2)))
# Exact rational unit phases, 0<r<1.
Z={(F(0),F(1)),(F(0),-F(1)),(F(-1),F(0)),(F(1),F(0))}
for t in (F(a,b) for a in range(-16,17) for b in range(1,17)):
    Z.add(((1-t*t)/(1+t*t),2*t/(1+t*t)))
for r in (F(1,k) for k in range(2,33)):
    for a,b in sorted(Z):
        check('unit phase',a*a+b*b==1)
        f=lambda d,z:(1-r*r)/(1+r*r-2*d*r*z[0])
        p,m=f(1,(a,b)),f(-1,(a,b))
        check('positive bank densities',p>0 and m>0)
        check('time conjugation invariance',p==f(1,(a,-b)) and m==f(-1,(a,-b)))
        check('bank branch equality', (p==m)==(a==0))
        if a==0:check('both branch densities positive equal at imaginary phase',p==m==(1-r*r)/(1+r*r))
        # Oriented screen coordinates: q(x+iy), conjugation reverses phase, not time-energy sign.
        for x,y in [(F(1),F(0)),(F(0),F(1)),(F(3,5),F(4,5))]:
            u,v=a*x-b*y,b*x+a*y
            check('screen norm',u*u+v*v==x*x+y*y)
            check('screen parity', (u,-v)==(a*x-(-b)*(-y),(-b)*x+a*(-y)))
# Quaternion right multiplication by i commutes with left units but is skew, not symmetric.
# independently use abstract signed-unit multiplication and standard inner product
for q,x in product(Q,repeat=2):
    check('commuting right unit',mul(q,mul(x,(1,0,0)))==mul(mul(q,x),(1,0,0)))
def dot(q,r):return (-1)**(q[2]^r[2]) if q[:2]==r[:2] else 0
for x,y in product(Q,repeat=2):
    check('right imaginary skew',dot(mul(x,(1,0,0)),y)==-dot(x,mul(y,(1,0,0))))
check('right imaginary not symmetric',dot(mul(one,(1,0,0)),(1,0,0))!=dot(one,mul((1,0,0),(1,0,0))))
# Flat comparison: rational momentum on a signed axis. h is diagonal at k=(0,0,k3).
for k in range(-32,33):
    h=(k,-k,-k,k)
    check('Weyl h square/trace',all(a*a==k*k for a in h) and sum(h)==0)
    if k:
        p=tuple((1+F(a,abs(k)))/2 for a in h)
        check('Weyl P+ rank 2',sum(p)==2 and all(a*a==a for a in p))
    else:check('Weyl zero mode no sign gap',h==(0,0,0,0))
for k,v in n.items():print(k,v)
print('PASS',sum(n.values()),'exact finite controls; separate arithmetic comparison, not Lean or physical evidence')
