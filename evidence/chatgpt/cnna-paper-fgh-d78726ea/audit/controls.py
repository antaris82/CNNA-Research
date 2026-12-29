"""Independent finite tests. Run with standard Python 3, without -O."""
from fractions import Fraction as Q
from math import acos,cos,pi,sqrt,floor,sin,isclose
from itertools import product, permutations
from collections import Counter
if not __debug__:raise SystemExit('assertions must be active')
def controlF():
    x=(1,-1,-1,-1,1,1,1,-1,1,1,-1,1)
    y=(1,-1,-1,1,1,-1,-1,-1,-1,1,-1,1)
    def ac(z):
        return [sum(a*b for a,b in zip(z,z[k:])) for k in range(len(z)+1)]
    assert ac(x)==ac(y)
    assert all(y!=tuple(e*q for q in t[j:]+t[:j]) for e in [1,-1] for t in (x,x[::-1]) for j in range(len(t)))
    assert Q(227,256)**2-Q(157,256)**2==Q(105,256)
    print('F   exact all-lag and 48 sign/shift/reversal tests',ac(x))
    def nn(x):
        a,b=x
        if a>=0 and b>=0:return True
        if a<0 and b<0:return False
        return a*a>=7*b*b if a>=0 else a*a<=7*b*b
    def train(seed,reset):
        u,v=Q(1),Q(0)
        r=[(seed,Q(0)),(1-seed if reset else seed,Q(0))]
        w='';s=Q(0)
        for j in range(120):
            assert u*u+7*v*v==1
            da=[]
            for i,sign in enumerate([1,-1]):
                a,b=(seed if i==0 else 1-seed,Q(0)) if reset else r[i]
                a+=Q(1,2);b+=sign*u*v
                d=int(nn((a-1,b)))
                r[i]=(a-d,b)
                assert nn(r[i]) and not nn((a-d-1,b))
                da.append(d)
            assert sum(da)==int(j>0 or reset)
            w+='A' if da[0] else ('B' if da[1] else '.')
            s+=u*v
            u,v=(-3*u-7*v)/4,(u-3*v)/4
            assert s==2*v*((-u-3*v)/4)
        return w
    c,h,l=train(Q(0),False),train(Q(7,8),True),train(Q(1,8),True)
    assert (c[:6],h[:6],l[:6])==('.BBAAB','ABAAAB','BBBABB')
    for k in range(0,120,3):
        assert h[k:k+3].count('A')>=2 and l[k:k+3].count('A')<=1
    print('F   exact Q(sqrt(7)), 120 inputs, carry and reset',c[:6],h[:6],l[:6])
    p=acos(3/4);b=acos((2*sqrt(7)-3)/4)
    want=[0,(pi-p-b)/(2*pi),(7*p+b-pi)/(2*pi)]
    N=400000
    z=[floor(j/2+(cos((2*j-1)*p)-cos(p))/sqrt(7)) for j in range(1,N+5)]
    d=[b-a for a,b in zip(z,z[1:])]
    assert all(v in [0,1] for v in d)
    f=[sum((1-u)*v for u,v in zip(d[:N],d[j:]))/N for j in range(3)]
    assert max(abs(u-v) for u,v in zip(want,f))<.0002
    table=Counter(zip(d[:N],d[1:N+1]))
    assert abs(table[(0,1)]-table[(1,0)])<=1
    print('F   numerical prefix after startup, N =',N,'ordered lags',f,'limits',[round(x,9) for x in want])
    print('F   AA AB BA BB',*(table[x] for x in ((1,1),(1,0),(0,1),(0,0))))
    a=Q(329,512)
    mean=1+4*a*a/(1+a*a)**2
    assert abs(float(mean)-1.82734)<.00001
    w=Q(4,5)+Q(2,5)*1j
    assert abs(w*(16-8j)-16)<1e-12
    print('F   dwell mean',round(float(mean),9))
    for e in [Q(1,7),Q(3,5),Q(7,8)]:
        assert e**2-e**6>0 and -e**6<0
    for u,v,g in product(range(5),repeat=3):
        if g<=u:assert (u+1,v-1)==(u-g+1+g,v+g-1-g)
def controlG():
    for k in range(1,18):
        w=[j+1 for j in range(k)]
        bracket=[a-b for a,b in zip(w+[0],[0]+w)]
        assert bracket==[1]*k+[-k] and sum(bracket)==0
        for j in range(k+1):
            z=2*Q(j,k)-1
            u=Q((j+1)*(k-j),k*k);v=Q(j*(k-j+1),k*k)
            assert v-u==z/k and z*z+2*(v+u)==1+Q(2,k)
    for r in [Q(1,3),Q(2,5),Q(3,4),Q(3,2)]:
        a=(1-r*r)/(1+r*r);b=2*r/(1+r*r)
        c=[Q(1),a]
        for j in range(7):c.append(2*a*c[-1]-c[-2])
        def quadratic(x,k):return sum(u*v*k[i+j] for i,u in enumerate(x) for j,v in enumerate(x))
        h=[0,-2*a*a,3*a,-1];g=[x-a*y for x,y in zip([0]+h,h+[0])]
        assert quadratic(h,c)==-b*b and quadratic(g,c)==b**4
        assert quadratic(h,[a**j for j in range(9)])==quadratic(g,[a**j for j in range(9)])==0
    for q in range(2,31):
        a=Q(q-1,q**3)
        f=lambda t:(1+t)**2*a-4*t
        assert f(a)<0<f(a*a)
        for n in range(1,20):
            for r in [Q(0),Q(1,q*q),Q(1,q),Q(2,q)]:
                s=sum((q-1)*q**j*r**j for j in range(n))
                assert (1-q*r)*s==(q-1)*(1-(q*r)**n)
                if q*r==1:assert s==n*(q-1)
                if r==Q(1,q*q):
                    t=sum(Q(1,(q-1)*q**j) for j in range(n))
                    assert s==(q-1)**2*t
    assert Q(9,16)+Q(1,16)*Q(1,3)==Q(7,12)
    print('G   cutoff bracket, both reflection witnesses, signed roots and D1 relation PASS')
def controlH():
    hits=set();count=0
    for q in range(2,15):
        for m in range(q+1,36):
            u=Q(m-q,q*(m-1))
            a,b,c=2*u-1,2*(1-u),-2*u
            x,y=Q(0),Q(1)
            for n in range(1,25):
                x,y=a*x+b*y,c*x+a*y
                assert u*x*x+(1-u)*y*y==1-u
                assert (x==0)==((q,m) in [(2,3),(3,9)] and n%3==0)
                if x==0:hits.add((q,m))
                count+=1
    assert len(hits)==2
    orientations=[p for p in permutations(range(3)) if all(k!=v for k,v in enumerate(p))]
    for p in orientations:
        x,s=0,1
        for k in range(6):
            if x!=0 and p[x]!=0:s=-s
            x=p[x]
            if k==2:assert x==0 and s==-1
        assert (x,s)==(0,1)
    assert len(orientations)==2
    print('H   exact single-plane tests',count,'resonant pairs',sorted(hits),'controller orientations',len(orientations))
    for n in range(2,40):
        A=Q(n*n-1,n**6)
        assert 16*A*(1-A)>=Q(1,n**4)
        assert 8*n**4*Q(1,n**6)+2*Q(290,n**2)==Q(588,n**2)
    for x,y,z,t in product(range(1,6),repeat=4):
        T,U=Q(x+z),Q(y+t)
        a,b,c,d=T*y/U,U*x/T,T*t/U,U*z/T
        assert a*b==x*y and c*d==z*t and a+c==T and b+d==U
        assert (x*x+y*y+z*z+t*t)**2==(x*x-y*y+z*z-t*t)**2+4*(x*y+z*t)**2+4*(x*t-y*z)**2
    print('H   chord budget, reflection, packet spread, cutoff sphere PASS')
if __name__=='__main__':
    controlF();controlG();controlH()
