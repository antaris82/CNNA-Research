from fractions import Fraction as Q
from itertools import product
import math,json
pairs=0
for x,y in product(map(Q,range(-6,7)),repeat=2):
    a,b=(x+y)/2,(x-y)/2
    assert (a+b,a-b)==(x,y)
    L,R=2*a*a,2*b*b
    assert L+R==x*x+y*y
    assert (L==0)==(x==-y) and (R==0)==(x==y)
    assert (L-R)==2*x*y
    assert 2*((x-y)/2)**2==R
    phases=[(x,y),(-y,x),(-x,-y),(y,-x)]
    assert sum((u+v)**2/2 for u,v in phases)/4==(x*x+y*y)/2
    assert sum((u-v)**2/2 for u,v in phases)/4==(x*x+y*y)/2
    pairs+=1
trace_checks=0
for p in range(2,41):
    t=4*Q(p-1,p**3)-2
    assert -2<t<-1 and t.denominator>1
    a,b=t.numerator,t.denominator
    prev,cur=2,a
    for k in range(1,129):
        assert math.gcd(cur,b)==1
        assert cur!=0 and abs(cur)!=2*b**k
        prev,cur=cur,a*cur-b*b*prev
        trace_checks+=1
rows=[]
for p in [10,30,100,300,1000,10000]:
    a=math.asin(math.sqrt((p-1)/p**3))
    n=math.floor(math.pi/(16*a)+.5)
    err=4*n*a-math.pi/4
    wrong=math.sin(err)**2
    assert wrong<=4*a*a+1e-14
    rows.append(dict(p=p,double_ticks=n,wrong_weight=wrong,bound=4*a*a))
print(json.dumps(dict(exact_feeder_pairs=pairs,exact_trace_checks=trace_checks,near_mirror=rows,status='PASS'),indent=2))
