from quad import Q, R, coerce, floor, zero, one
from math import lcm
eta=R(81,337);half=R(1,2);quarter=R(1,4);coeff=R(3,28)
fixed=[-R(3,4),quarter,quarter*7,half,coeff,half,eta*half,half-quarter,half*eta-quarter]
D=2*lcm(*(x.denominator for x in fixed))
checks=0; x,y=R(1),R(0); total=[zero,zero]
for k in range(96):
    # Independent exact rational pair phases and cumulative sums.
    weights=[Q(half,x*y),Q(half,-x*y)]
    Dk=D**(2*k+1)
    for i in range(2):
        for frac,prev in ((eta,total[i]),(R(1),total[i]+eta*weights[i])):
            dose=total[i]+frac*weights[i]
            z=floor(dose)
            v=dose-z
            conj_other=total[1-i]+frac*weights[1-i]-z
            assert conj_other==Q(v.a,-v.b)
            assert (Dk*v.a).denominator==(Dk*v.b).denominator==1
            assert coerce(-5)<=conj_other<=coerce(5)
            checks+=3
            if z>floor(prev):
                assert zero<v<one
                qnorm=(Dk**2)*(v.a*v.a-7*v.b*v.b)
                assert qnorm.denominator==1 and qnorm!=0
                assert one<=5*Dk**2*v
                checks+=3
    total=[total[i]+weights[i] for i in range(2)]
    x,y=-R(3,4)*x-R(7,4)*y,R(1,4)*x-R(3,4)*y
print('PASS',checks,'rational grid/conjugate/integer-norm/positive floor controls, 96 blocks; example common denominator',D)
# Exact joint near-even witness tests. B=4 is only an independently selected finite-test bound.
B=4
horizons=(2048,3072,4096)
best={n:None for n in horizons}
x,y=R(1),R(0); totals=[zero,zero]
for k in range(2*max(horizons)):
    w=(Q(half,x*y),Q(half,-x*y))
    pre=[totals[i]+eta*w[i] for i in range(2)]
    post=[totals[i]+w[i] for i in range(2)]
    if k%2:
        t=(k+1)//2
        for n in horizons:
            if best[n] is None and k<2*n:
                E=R(B,n)
                if all(post[i]<t+E and pre[i]+E<=post[i] for i in range(2)):
                    best[n]=k
    totals=post
    x,y=-R(3,4)*x-R(7,4)*y,R(1,4)*x-R(3,4)*y
    if all(v is not None for v in best.values()):break
assert all(v is not None for v in best.values()),best
print('PASS 3 exact joint near-even finite witnesses:',best,'test B=4, not a universal calibrated constant.')
