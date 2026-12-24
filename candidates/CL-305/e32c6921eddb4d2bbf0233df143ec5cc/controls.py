from fractions import Fraction as Q
from itertools import product

G=Q(3033,2048)
sharp=0
for t in (Q(n,64) for n in range(-64,65)):
    a,b=G*(1+t)**2,G*(1-t)**2
    ex,ey=2*G,2*G*t*t
    m=a-b
    assert a+b==ex+ey and m==4*G*t and m*m==4*ex*ey
    assert (a>b)==(t>0)
    sharp+=1

# x + y sqrt(7)i, square readout X=x².
def rotate(a):
    x,y=a
    return ((-3*x-7*y)/4,(x-3*y)/4)
x,y=Q(1),Q(0)
D=Q(0) # coefficient of sqrt(7) in the centered cumulative ledger
checked=0
disturbed=0
for n in range(512):
    assert x*x+7*y*y==1
    nx,ny=rotate((x,y))
    X,Y=x*x,nx*nx
    D+=x*y
    # wA-.5 = sqrt(7)xy; gain and slope multiplied in Q(sqrt(7)).
    assert 21*x*y==8*Y-X-Q(7,2)
    assert Q(21,4)*D==X+Y-Q(25,16)
    checked+=1
    for a,b in product((Q(-1,32),Q(0),Q(1,32)),repeat=2):
        # ypert on same native plane. Observe two perturbed quadratic reads.
        # Norm is the actual full 2D perturbation norm; use rational amplitude
        # envelope r=|a|+3|b| (sqrt(7)<3), e=||ypert||².
        e=a*a+7*b*b
        r=abs(a)+3*abs(b)
        Xp=(x+a)**2
        ap,bp=rotate((a,b))
        Yp=(nx+ap)**2
        # Exact projection-energy deviation identity and uniform budget.
        assert Xp-X==a*a+2*x*a and Yp-Y==ap*ap+2*nx*ap
        assert a*a+7*b*b==ap*ap+7*bp*bp
        assert abs(Xp-X)<=e+2*r and abs(Yp-Y)<=e+2*r
        # End ledger discrepancy multiplied by gain:
        assert abs(Xp+Yp-X-Y)<=2*(e+2*r)
        # Momentary discrepancy multiplied by slope (coefficient a=1/8).
        assert abs((Yp-Y)-Q(1,8)*(Xp-X))<=Q(9,8)*(e+2*r)
        disturbed+=1
    x,y=nx,ny
print(f'{sharp} sharp calibrated-source fixtures; {checked} exact binary orbit prefixes; {disturbed} two-read perturbation controls.')
