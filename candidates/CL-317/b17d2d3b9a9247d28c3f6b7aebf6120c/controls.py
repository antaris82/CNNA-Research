from fractions import Fraction as F
from itertools import product
checks=0
def ck(v):
    global checks
    assert v
    checks+=1
# Exact scalar arithmetic for actual adjacent response lambda;
# represent x+y*q as pair (x,y), with q^2 known rationally.
for b in range(32):
    lam=F(b+1,(b+2)**3)
    a=1-8*lam*(1-lam)
    q2=16*lam*(1-lam)*(1-2*lam)**2
    ck(a*a+q2==1)
    ck(a>0 and q2>0)
    def mul(x,y):
        return (x[0]*y[0]+q2*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def sub(x,y):
        return (x[0]-y[0],x[1]-y[1])
    for r,t in product([F(k,3) for k in range(-9,10)],[F(k,5) for k in range(-12,13) if k]):
        u=1/t
        budget=r*r+u*u+2*t*t
        # The second reads -q^3*r +/- a*t.
        plus=(a*t,-q2*r)
        minus=(-a*t,-q2*r)
        D=sub(mul(minus,minus),mul(plus,plus))
        ck(D==(0,4*q2*a*r*t))
        ck(mul(D,D)[0]==16*q2**3*a*a*r*r*t*t)
        ck(8*r*r*t*t+(4*t*t-budget)**2==budget*budget-8)
        ck(mul(D,D)[0]<=2*q2**3*a*a*(budget*budget-8))
        ck((D==(0,0))==(r==0))
        ck(budget*budget>=8)
    # Exact attainment at r=u=t=1; total prepared energy = 4.
    B=F(4);D=(F(0),4*q2*a)
    ck(mul(D,D)[0]==2*q2**3*a*a*(B*B-8))
    # At zero load the phase contrast vanishes, despite a nonzero reference.
    ck(sub(mul((a,F(0)),(a,F(0))),mul((-a,F(0)),(-a,F(0))))==(0,0))
print('exact rational scalar checks:',checks)
print('32 adjacent parameters; signed contrast in Q[q]/(q^2-q2), squared inequalities evaluated in Q.')
