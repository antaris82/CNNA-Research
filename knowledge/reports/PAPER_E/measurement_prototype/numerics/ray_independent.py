"""Lipschitz enclosure for the seven-row H11 test using rational centres."""
from fractions import Fraction as Q
from math import isqrt

D=10**24
h=isqrt(7*D*D)
edges=[Q(0),Q(4,9),Q(2,3)]

def next_balance(R, fraction, w):
    a,b=[r+fraction*u-1 for r,u in zip(R,w)]
    v=[x+(1-min(1,max(0,3*x/2)))**2 for x in (a,b,*[x for x in edges if a<=x<=b])]
    return Q(min(v)*D//1,D),Q(-(-max(v)*D//1),D)

def test(t,delta):
    # |d cos^2(arctan t - j phi) / dt| <= 1 on every subinterval
    c,s,n=1,0,1
    wts=[]
    for j in range(7):
        a,b=sorted((1+(c*(1-t*t)+2*s*t*Q(r,D))/(n*(1+t*t)))/2 for r in (h,h+1))
        wts.append((a-delta,b+delta) if j else (1/(1+(t-delta)**2),1/(1+(t+delta)**2)))
        c,s,n=c-21*s,3*c+s,n*8
    R=(Q(1,2),Q(1))
    out=[]
    for w in reversed(wts):
        E=next_balance(R,Q(81,337),w)
        R=next_balance(E,Q(256,337),w)
        out.append((w[0],E[0],R[0]))
    return out

if __name__=="__main__":
    radius=Q(1,10000*128)
    bounds=[test(Q(-901,10000)+radius*(1+2*i),radius) for i in range(128)]
    for j in range(7):
        w,r,s=[min(x[j][k] for x in bounds) for k in range(3)]
        print(6-j,*(v*10**12//1 for v in (w,r,s)))
    g=Q(3,2)*(r+Q(256,337)*w-1)
    if w<Q(991947361400,10**12) or r<Q(928343734403,10**12) or g<=Q(101,100):
        raise ArithmeticError(g)
    print("scale 10^12, lower bounds w, r_early, r_late. Final scaled excess >",g*10**10//1,"/ 10^10")
