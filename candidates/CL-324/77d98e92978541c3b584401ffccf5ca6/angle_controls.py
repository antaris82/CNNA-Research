from fractions import Fraction as R
from math import isqrt
from controls import Q, coerce, floor, zero, one

checks=0
# Rational unit-circle points: exact stereographic coordinates and doubled folded cosine.
pts=[]
for u in range(-16,17):
    t=R(u,8); z=(1-t*t)/(1+t*t); y=abs(2*t/(1+t*t));pts.append((z,y))
for x,s in pts:
    for y,t in pts:
        if (x>=0 and y>=0) or (x<=0 and y<=0):
            dot=x*y+s*t; gx=1-dot
            x1,s1=2*x*x-1,abs(2*x*s); y1,t1=2*y*y-1,abs(2*y*t)
            dot1=x1*y1+s1*t1; g1=1-dot1
            assert 0<=dot<=1 and 0<=gx<=1
            assert dot1==2*dot*dot-1
            assert g1==2*gx*(2-gx) and g1>=2*gx
            checks+=4
    if x>=R(3,4):
        x1,s1=2*x*x-1,2*x*s; d=1-x; d1=1-x1
        assert 0<=x1<=1
        assert d1==2*d*(1+x) and d1>=2*d
        assert x*(1+2*d1)>=1+2*d
        assert s*(1+2*d)<=R(1,2)*s1*(1+2*d1)
        checks+=5
# Actual cumulative early ledger and fixed parity: independent exact floor comparison.
eta=R(81,337); half=R(1,2); x,y=R(1),R(0); a0=Q(R(0),R(3,28)); totals=[zero,zero]
early_hits=[[0,0,0],[0,0,0]]; late_hits=[[0,0,0],[0,0,0]]
for k in range(1536):
    C=x*x-7*y*y; Y=Q(R(0),2*x*y)
    for i in range(2):
        sign=1 if i==0 else -1; w=Q(half,sign*x*y)
        def profile(f):return coerce(R(k%2,2)+f/2)+sign*(-a0+a0*C+(f/2-R(1,4))*Y)
        before=totals[i];mid=before+eta*w;after=before+w
        assert before==coerce(k//2)+profile(R(0)) and mid==coerce(k//2)+profile(eta)
        assert after==coerce(k//2)+profile(R(1))
        checks+=3
        early= floor(mid)>floor(before); late=floor(after)>floor(mid)
        if (i==0 and k%2==0 and k>=2) or (i==1 and k%2==1):
            threshold=k//2+(i==1)
            a,b=profile(R(0)),profile(eta)
            if coerce(i-1)<=a<coerce(i)<b<coerce(i+1):
                assert early and floor(mid)==threshold
                v=mid-floor(mid);assert v==b-i;checks+=2
                for z,e in enumerate((R(1,5),R(1,20),R(1,100))):
                    if zero<v<e: early_hits[i][z]+=1
        if k%2 and zero<profile(eta)<one<profile(R(1))<2:
            assert late and floor(after)==k//2+1;checks+=1
            v=after-floor(after);assert v==profile(R(1))-1;checks+=1
            for z,e in enumerate((R(1,5),R(1,20),R(1,100))):
                if zero<v<e:late_hits[i][z]+=1
        totals[i]=after
    x,y=-R(3,4)*x-R(7,4)*y,R(1,4)*x-R(3,4)*y
assert all(min(x)>0 for x in early_hits+late_hits)
print(f'PASS {checks} exact controls; early small-excess counts {early_hits}; late small-excess counts {late_hits}, thresholds 1/5, 1/20, 1/100 over 1536 blocks. Tests verify algebra and finite actual counter cases, not limiting frequencies.')
