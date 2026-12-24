from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import isqrt

getcontext().prec = 50

def dec(v):
    return D(v.numerator) / D(v.denominator)


def check(test):
    if not test:
        raise ArithmeticError("control failed")


for geometry, h, ca, ha, cb, hb, a, b in [
    ('SL',17145000,94800,5570000,63800,5860000,1703,1090),
    ('TL',18345000,99000,6130000,62200,6100000,1616,1019),
]:
    alpha = F(4,h) / F(ca,ha) / F(cb,hb)
    rounded = F(4,h) / F(a,100000) / F(b,100000)
    print(geometry, "Table I",alpha,f"{dec(alpha):.12f}", "rounded singles", f"{dec(rounded):.12f}")


count = 17145000
h, p = F(56,100), F(1703,100000)
m = (count - 1) * p**2
factor = 2*(1-h)/(2-h)
var = (count-1)*p**2*(1-p**2)+2*(count-2)*p**3*(1-p)
sig = dec(var).sqrt()
check(factor==F(11,18))
print("planning AA, iid, retained H6, iid sd, mean shift / iid sd",
      *(f"{v:.9f}" for v in (dec(m),dec(factor*m),sig,dec((1-factor)*m)/sig)))
for a in [D('0.75'), D('0.50')]:
    p0=1-a**6
    lower=(a*p0.sqrt()-(1-a**2).sqrt()*a**3)**2
    print("ready response",a,f"{lower:.15f}")


N = 6000
scale = 6 * 10**12
check(scale % (2*N)==0)
pulses = [(0,0)]
u, v, d = 3,-9,4
for n in range(1,N+1):
    b=u-3*(d//4)
    q=isqrt(((b*scale)**2)//(7*d*d))
    if n==1:
        check(b==0)
        da,db=0,0
    else:
        check(b!=0)
        da,db=(q,-q-1) if b>0 else (-q-1,q)
    sa,sb=n*scale//2+da,n*scale//2+db
    for s in (sa,sb):
        bound = 22*n*scale//10**10
        check(scale*22 % 10**10==0)
        check(bound <= s%scale < scale-bound)
    pulses.append((sa,sb))
    u,v,d=v,v-16*u,d*4
print("6000 endpoint checks on each arm for cumulative perturbations bounded by 2.2e-9 n: PASS")


def marks(cumulative):
    a0,b0=0,0
    rows=[]
    for a,b in cumulative[1:]:
        a,b=a//scale,b//scale
        rows.append((a-a0,b-b0))
        a0,b0=a,b
    check(rows[0]==(0,0))
    return rows[1:]


m0=marks(pulses)
for lag,want in [(1,1391),(2,2749),(100,42),(752,3)]:
    sample=list(zip(m0,m0[lag:]))
    pairs=sum(left[1]*right[0] for left,right in sample)
    check(pairs==want)
    print("B to A",lag,len(sample),pairs)
for total6,want in [(0,0),(6,0),(60,0),(600,3),(1000,4),(6000,23),(60000,147)]:
    delta0=F(total6,10**6)*scale/N
    check(delta0.denominator==1)
    delta=delta0.numerator
    m1=marks([(a,b+i*delta) for i,(a,b) in enumerate(pulses)])
    c=Counter(m1)
    check(all(a in (0,1) and b in (0,1) for a,b in c))
    check(c[0,0]==c[1,1]==want)
    print("rotating, cumulative drift",f"{total6/10**6:.6f}", "active 00/11",c[0,0],c[1,1])


epsilon=scale//10**12
a,b=scale//2+epsilon//2,scale//2-epsilon//2
check(a+b==scale and a==b+epsilon and epsilon*N<scale)
for dose in (b,a):
    rows=marks([(i*a,i*dose) for i in range(N+1)])
    c=Counter(rows)
    check((c[0,0],c[1,1])==((0,0) if dose==b else (2999,3000)))
    print("constant, cumulative drift",F(N*(a+dose-scale),scale),"active 00/11",c[0,0],c[1,1])
print("PASS")
