from fractions import Fraction as Q
from itertools import product

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def scale(c,a): return (c*a[0],c*a[1])
def ge(a):
    x,y=a
    if x>=0: return y>=0 or x*x>=7*y*y
    return y>=0 and 7*y*y>=x*x

def step(r,w):
    a=add(r,w); hit=int(ge(add(a,(-1,0))))
    return add(a,(-hit,0)),hit

def lt(a,b): return not ge(add(a,scale(-1,b)))
def eq(a,b): return a==b

def weights(n):
    x,b=Q(1),Q(0)
    for _ in range(n):
        assert x*x+7*b*b==1
        yield (Q(1,2),x*b),(Q(1,2),-x*b)
        x,b=(-3*x-7*b)/4,(x-3*b)/4

h=Q(81,337); n=128; ws=list(weights(n)); checks=0; early=late=0
seeds=[Q(i,8) for i in range(8)]+[Q(1,3),Q(2,3),Q(1,7),Q(6,7)]
for a,b in product(seeds,repeat=2):
    r=(a,0); t=(b,0); count=0; frac=(a+b)%1
    for k,(u,v) in enumerate(ws):
        R=add(r,t); r1,ea=step(r,scale(h,u)); t1,eb=step(t,scale(h,v))
        r2,la=step(r1,scale(1-h,u)); t2,lb=step(t1,scale(1-h,v))
        rr,aa=step(r,u); tt,bb=step(t,v)
        assert (r2,t2,ea+la,eb+lb)==(rr,tt,aa,bb)
        S=add(rr,tt); M=add(r1,t1)
        assert add(M,(ea+eb,0))==add(R,(h,0))
        assert add(S,(aa+bb,0))==add(R,(1,0)); count+=aa+bb
        assert add(S,(count,0))==(k+1+a+b,0)
        assert ge(rr) and lt(rr,(1,0)) and ge(tt) and lt(tt,(1,0))
        if k>=1:
            assert (S==(1,0))==(frac==0)
            if frac:
                lo=not lt((frac,0),rr)
                assert S==(frac if lo else 1+frac,0)
                if k>=2:
                    prev_lo=not lt((frac,0),r)
                    assert aa+bb==(1 if prev_lo==lo else (0 if prev_lo else 2))
        if a==b==0:
            assert aa+bb==(k>0)
            if k:
                assert M==((h if ea+eb else 1+h),0)
                early+=ea+eb; late+=la+lb
            else: assert M==(h,0) and ea+eb+la+lb==0
        checks+=1
        r,t=rr,tt
assert early>0 and late>0
print('exact rational quadratic-field seed/block checks',checks,'seeds',len(seeds)**2,'blocks',n)
print('empty-seed active early and late',early,late,'middle gap exactly 1; startup aliases early branch')
print('strict half-gap common reading impossible; midpoint',h+Q(1,2),'at equality')
