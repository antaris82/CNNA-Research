"""Outward rational bounds for a bright H11 control at gain 3/2, T=1."""
from fractions import Fraction as Q
from math import isqrt

D = 10**12
root = isqrt(7*D*D)
a, b = Q(-901,10000), Q(-899,10000)
def box(x,y):
    return Q(x*D//1,D), Q(-((-y*D)//1),D)

def weight(u,v,d):
    # cos(p-2j phi)=[u(1-t^2)+2v sqrt(7)t]/[d(1+t^2)].
    h = [u*(1-t*t) for t in (a,b)]
    k = [2*v*t*Q(s,D) for s in (root,root+1) for t in (a,b)]
    w = [(1+n/(d*(1+t*t)))/2 for t in (a,b)
         for n in (min(h)+min(k),max(h)+max(k))]
    return box(min(w),max(w))

def step(R,w,q):
    l,h = R[0]+q*w[0]-1, R[1]+q*w[1]-1
    def F(x):
        if x<=0:
            return 1+x
        return x+max(0,1-Q(3,2)*x)**2
    pts = [l,h]+[x for x in (Q(0),Q(4,9),Q(2,3)) if l<=x<=h]
    return box(min(map(F,pts)),max(map(F,pts)))

def main():
    u,v,d = 1,0,1
    weights = []
    for _ in range(7):
        weights.append(weight(u,v,d))
        u,v,d = u-21*v,3*u+v,8*d
    r = Q(1,2),Q(1)
    print('j w_min w_max lower_r_after_early upper_r_after_early lower_r_after_late upper_r_after_late')
    for j in range(6,-1,-1):
        w = weights[j]
        mid = step(r,w,Q(81,337))
        r = step(mid,w,Q(256,337))
        print(j,*(int(x*D) for x in (*w,*mid,*r)))
    control = Q(3,2)*(mid[0]+Q(256,337)*w[0]-1)
    if control <= Q(101,100):
        raise ArithmeticError(control)
    print('scale',D,'lower control',control,'> 101/100')
if __name__ == '__main__':
    main()
