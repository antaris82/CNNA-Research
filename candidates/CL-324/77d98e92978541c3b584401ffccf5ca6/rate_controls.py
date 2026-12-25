from fractions import Fraction as R
from itertools import product

# Exact rational unit-circle checks of transverse same-side inverse stability,
# the rotation identity, and the width of a clipped angular cover.
def pt(t): return (1-t*t)/(1+t*t),2*t/(1+t*t)
pts=[pt(R(i,12)) for i in range(-36,37)]
n=0
for (a,b),(x,y),(X,Y) in product(pts[::8],pts[::2],pts[::3]):
    L=a*x+b*y; S=b*x-a*y
    K=a*X+b*Y; T=b*X-a*Y
    assert L*L+S*S==1==K*K+T*T
    if S*T>0 and abs(S)>=R(1,4) and abs(T)>=R(1,4):
        assert abs(S-T)<=4*abs(L-K)
        assert abs(x-X)<=5*abs(L-K) and abs(y-Y)<=5*abs(L-K)
    n+=1
for (a,b),(x,y),(c,t) in product(pts[::8],pts[::2],pts[::3]):
    if not (0<=c<=1 and 0<=t): continue
    L=a*x+b*y; S=b*x-a*y
    X=c*x-t*y; Y=t*x+c*y
    assert X*X+Y*Y==1
    d=a*X+b*Y-L
    assert d==S*t-L*(1-c)
    assert 0<=1-c<=t*t
    if S>0 and t<=S/2:
        assert S*t/2<=d<=3*S*t/2
    n+=1
for θ,r,z in product([R(i,40) for i in range(41)],[R(i,100) for i in range(1,25)],[R(i,40) for i in range(41)]):
    I=(θ-r,θ) if θ>R(1,4) else (θ,θ+r)
    assert 0<=I[0]<=I[1]<=1 and I[1]-I[0]==r
    assert not I[0]<=z<=I[1] or abs(z-θ)<=r
    n+=1
print(f'PASS {n} exact rational stability, rotation and local interval controls. These are not proof of limiting frequencies.')
