from fractions import Fraction as Q
from itertools import product
import json, math

def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[0],-x[1]
def mul(x,y,D): return x[0]*y[0]+D*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def scale(x,k): return x[0]*k,x[1]*k
def sgn(x,D):
    a,b=x
    if not b: return (a>0)-(a<0)
    if not a: return (b>0)-(b<0)
    if (a>0)==(b>0): return (a>0)-(a<0)
    c=a*a-D*b*b
    return ((c>0)-(c<0))*((a>0)-(a<0))

def one_sided(p):
    l=Q(p-1,p**3); c=1-8*l*(1-l); D=1-c*c
    assert c>0 and D>0
    X,Y=Q(1),Q(0)
    for n in range(1,p+1):
        x,y=c*X-D*Y,X+c*Y
        assert x*x+D*y*y==1
        diff=x*x-D*y*y
        assert diff!=0
        if diff<0:
            assert X>0 and Y>=0 and X*X>D*Y*Y
            return n-1,X,Y,D
        X,Y=x,y
    raise AssertionError('no crossing')

cases=0; scans=0; rows=[]
for p in list(range(2,81))+[100,128,256,512]:
    n,C,Y,D=one_sided(p); scans+=1
    # x+y = C - sqrt(D)Y + t(C+sqrt(D)Y)
    # x-y = C + sqrt(D)Y - t(C-sqrt(D)Y)
    for t in [Q(0),Q(1,2),Q(1,3)]+[Q(1,2**k) for k in range(2,13)]:
        L=(C*(1+t),Y*(t-1)); R=(C*(1-t),Y*(1+t))
        assert sgn(L,D)>0 and sgn(R,D)>0
        EL=scale(mul(L,L,D),Q(1,2)); ER=scale(mul(R,R,D),Q(1,2))
        assert add(EL,ER)==(1+t*t,0)
        WL=scale(EL,1/(1+t*t)); w0=t*t/(1+t*t)
        dev=add(WL,(-w0,0)); assert sgn(add((Q(4,p),0),neg(dev)),D)>=0
        assert sgn(add((Q(4,p),0),dev),D)>=0
        # sharp uniform error squared <= D; t=0 leakage <= D
        assert sgn(add((D,0),neg(mul(dev,dev,D))),D)>=0
        if not t: assert sgn(add((D,0),neg(WL)),D)>=0
        if p>=16: assert sgn(add((Q(9,20),0),neg(WL)),D)>=0
        cases+=1
    if p in [2,3,10,20,50,100,128,256,512]:
        # avoid cancellation in float: evaluate via angle for display only
        err=math.pi/4-n*4*math.asin(math.sqrt((p-1)/p**3))
        rows.append(dict(p=p,double_ticks=n,wrong_axis_weight=math.sin(err)**2,bound=float(D)))
# First-hit samples and same-prefix counterexamples, with exact moduli.
logic=0
for k in range(0,51):
    t=Q(1,2**(k+1)); w=t*t/(1+t*t)
    assert 0<w<=Q(1,5) and 1-w>=Q(4,5)
    for m in range(0,51):
        q=t if m>=k else Q(0)
        assert abs(t-q)<=Q(1,2**(m+1))
        assert abs(t*t-q*q)<=abs(t-q)
        if m<k: assert q==0 and w>0
        logic+=1
joint=0
for p in range(2,65):
    n,C,Y,D=one_sided(p)
    for k in [None,0,1,2,4,8,16,32,64,128]:
        t=Q(0) if k is None else Q(1,2**(k+1))
        tp=t if k is not None and k<=p else Q(0)
        L=(C*(1+tp),Y*(tp-1)); R=(C*(1-tp),Y*(1+tp))
        assert sgn(L,D)>0 and sgn(R,D)>0
        WL=scale(mul(L,L,D),1/(2*(1+tp*tp)))
        delta=add(WL,(-t*t/(1+t*t),0)); bound=Q(4,p)+Q(1,2**(p+1))
        assert sgn(add((bound,0),neg(delta)),D)>=0 and sgn(add((bound,0),delta),D)>=0
        joint+=1
print(json.dumps(dict(joint_prefix_rotation_cases=joint,schedule_arities=scans,exact_feeder_cases=cases,first_hit_prefix_cases=logic,rows=rows,status='PASS'),indent=2))
