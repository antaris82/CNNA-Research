"""Finite exact Q(sqrt(7)) check for actual ideal block/contact inputs.
Not a physical jitter bound, not a proof premise."""
from fractions import Fraction as Q
from dataclasses import dataclass
@dataclass(frozen=True)
class K:
    a: Q
    b: Q=Q(0)
    def __add__(x,y): return K(x.a+y.a,x.b+y.b)
    def __neg__(x): return K(-x.a,-x.b)
    def __sub__(x,y): return x+-y
    def __mul__(x,y): return K(x.a*y.a+7*x.b*y.b,x.a*y.b+x.b*y.a)
    def scale(x,k): return K(x.a*k,x.b*k)
    def sign(x):
        if not x.b:return (x.a>0)-(x.a<0)
        if not x.a:return (x.b>0)-(x.b<0)
        sa=(x.a>0)-(x.a<0);sb=(x.b>0)-(x.b<0)
        if sa==sb:return sa
        v=x.a*x.a-7*x.b*x.b
        assert v
        return sa if v>0 else sb
    def approx(x):return float(x.a)+float(x.b)*7**.5
Z=K(Q(0));U=K(Q(1));c,d=K(Q(-3,4)),K(Q(0),Q(1,4));eta=Q(81,337)
assert c*c+d*d==U and 0<eta<1
def cell(w):
    # Finite search by exact comparisons, no float used for the decision.
    assert w.sign()>=0
    lo,hi=0,1
    while (w-K(Q(hi))).sign()>=0:hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if (w-K(Q(m))).sign()>=0:lo=m
        else:hi=m
    assert (w-K(Q(lo))).sign()>=0 and (w-K(Q(lo+1))).sign()<0
    return lo
checks=0
N=160
x,y=U,-U;a,b=Z,Z
for k in range(N):
    wa,wb=(x*x).scale(Q(1,2)),(y*y).scale(Q(1,2))
    assert wa+wb==U
    early_a,early_b=a+wa.scale(eta),b+wb.scale(eta)
    late_a,late_b=a+wa,b+wb
    assert a+b==K(Q(k))
    assert early_a+early_b==K(Q(k)+eta)
    assert late_a+late_b==K(Q(k+1))
    checks+=4
    for start,early,late in [(a,early_a,late_a),(b,early_b,late_b)]:
        m,j,n=cell(start),cell(early),cell(late)
        assert j-m in [0,1] and n-j in [0,1] and n-m in [0,1]
        ri=early-K(Q(j));rd=early-K(Q(m))
        assert ri.sign()>=0 and (U-ri).sign()>0
        assert rd.sign()>=0 and (K(Q(2))-rd).sign()>0
        assert early==K(Q(j))+ri==K(Q(m))+rd
        assert late==early+(late-early)
        checks+=10
        for W in [early,late]:
            m0=cell(W)
            # Exact repeatability witness at integer repetitions n<=8.
            prev=0
            for nrep in range(1,9):
                nw=W.scale(Q(nrep));count=cell(nw)
                R=nw-K(Q(count))
                assert R.sign()>=0 and (U-R).sign()>0 and count<=prev+m0+1
                checks+=3;prev=count
            # Fixed-price gain envelope on actual input from scaled initial port.
            prev=None
            for g in range(7):
                scale=4**g;ngw=W.scale(Q(scale));count=cell(ngw)
                assert (ngw-K(Q(count))).sign()>=0 and (K(Q(count+1))-ngw).sign()>0
                if prev is not None:assert count+1<=4*(prev+1);checks+=1
                prev=count;checks+=2
    if k==3:
        A=[a,early_a,late_a];B=[b,early_b,late_b]
        assert a==K(Q(3,2),Q(-15,64)) and wa==K(Q(1,2),Q(45,256))
        assert [cell(v) for v in A]==[0,1,1] and [cell(v) for v in B]==[2,2,2]
        # Independent exact interval check on sqrt7 (rational enclosure).
        l,h=Q(2645751,1000000),Q(2645752,1000000);assert l*l<7<h*h
        e=Q(11,100)
        for label,vs in [('A',A),('B',B)]:
            for timing,v in zip(('before','early','late'),vs):
                lo=min(v.a+v.b*l,v.a+v.b*h);hi=max(v.a+v.b*l,v.a+v.b*h);m=cell(v)
                assert lo>Q(m)+e and hi<Q(m+1)-e
                print(label,timing,'exact',v.a,v.b,'enclosure',float(lo),float(hi),'cell',m,'distance > 0.11')
                checks+=2
        assert early_a.sign()>0 and (early_a-U).sign()>0
        # Early A mark can be 1 (immediate) or 0 (delayed); both end at 1.
        assert (early_a-K(Q(0))).sign()>0 and (K(Q(2))-early_a).sign()>0
        # Delaying at base and amplifying twice permits at most 15 by envelope.
        # Minimum normalized retained input > 2.78, < 2.80.
        retained=early_a.scale(Q(16))-K(Q(15))
        assert (retained-K(Q(278,100))).sign()>0 and (K(Q(280,100))-retained).sign()>0
        print('same terminal ledger; early A counts 1 or 0; delayed gain lower residual',retained.approx())
        checks+=9
    a,b=late_a,late_b
    x,y=c*x-d*y,d*x+c*y
# Boundary counterexample W=P: m0=0 and m0=1 are both compatible with Repeatable.
for m0 in (0,1):
    prev=0
    for n in range(1,129):
        a=max(n-1,0) if m0==0 else n
        assert 0<=n-a<=1 and a<=prev+m0+1
        if n==1:assert a==m0;checks+=1
        prev=a;checks+=2
print('exact finite checks',checks,'at',N,'blocks, 2 arms, 2 contacts, 8 copies, 7 gains; fixtures only')
