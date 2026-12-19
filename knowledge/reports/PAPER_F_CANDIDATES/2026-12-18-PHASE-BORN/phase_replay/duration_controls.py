"""Independent rational calculation of actual arm outputs with beta factors eliminated."""
from fractions import Fraction as Q
import itertools
if not __debug__:raise RuntimeError('run without optimization')
def check(P):
    g=Q(P-1,P**3)
    a=1-8*g*(1-g)
    h=1-a*a
    assert 0<a<1 and 0<h<1
    def run(y,swapped=False):
        first,second=(y,1) if swapped else (1,y)
        d=Q(0)
        left=right=Q(0)
        result=[]
        for n in range(10):
            # Stored physical amplitude equals beta times d.
            f1=h*d+a*first
            d=a*d-first
            f2=h*d+a*second
            d=a*d-second
            left+=f1*f1
            right+=f2*f2
            assert left+right+h*d*d==1+y*y
            if n>0:
                assert f2==a*f1
                assert (f1==0)==(a*(y if swapped else 1)+(1 if swapped else y)==0)
            result.append((f1,f2,left,right,h*d*d))
            first=second=0
        if not swapped:
            D=Q(0)
            weighted=Q(0)
            for i,(l,r,A,B,S) in enumerate(result):
                weighted+=(i+1)*(l*l+r*r)
                assert weighted+(i+1)*S==1+y*y+D
                assert A==a*a+h*D and B+S+h*D==1+y*y-a*a
                assert (1+a*a)*D==(1-a**(4*i))*(a+y)**2
                assert S==h*(a+y)**2*a**(4*i)
                D+=S
            mean=1+(a+y)**2/((1+a*a)*(1+y*y))
            assert 1<=mean<=2
            assert (mean==1)==(y==-a) and (mean==2)==(a*y==1)
        return result
    def delayed(C,S):
        assert C*C+S*S==1
        y,t=a*C,a*S
        delta=a*a*(a+y)+t
        d=Q(0)
        emitted=duration=moment=Q(0)
        for i in range(10):
            x1=1 if i==0 else 0
            x2=y if i==0 else t if i==1 else 0
            l=h*d+a*x1
            d=a*d-x1
            r=h*d+a*x2
            d=a*d-x2
            E=l*l+r*r
            emitted+=E
            moment+=(i+1)*E
            remaining=h*d*d+(t*t if i==0 else 0)
            assert emitted+remaining==1+a*a
            assert moment+(i+1)*remaining==1+a*a+duration
            duration+=remaining
            assert (1+a*a)*(duration-h*(a+y)**2-t*t)==(1-a**(4*i))*delta**2
            if i>=2:
                assert (l==0)==(r==0)==(a*a*(1+C)+S==0)
    delayed(-Q(1),Q(0))
    for j in [a*a,-a*a,Q(0),Q(1),-Q(1),Q(3,7),Q(-2,3)]:
        C,S=(1-j*j)/(1+j*j),2*j/(1+j*j)
        assert (a*a*(1+C)+S==0)==(j==-a*a)
        delayed(C,S)
    minus,plus=run(-a),run(a)
    for i,(l,r) in enumerate(zip(minus,plus)):
        assert l[2:]==(a*a,1,0)
        if i>0:assert r[2]>l[2] and r[3]<l[3] and r[4]>0
    assert run(h/a)[0][1]==0 and all(x*y!=0 for x,y,*_ in run(h/a)[1:])
    assert run(-a,True)[1][0]!=0
    for y in (Q(1),-Q(1),1/a,-a+Q(1,10**6),-a-Q(1,10**6)):run(y)
    if P==4:
        print('P=4, normalized (A,B,bank), after 2 rounds')
        for r in (minus,plus):print(*(str(u/(1+a*a)) for u in r[1][2:]))
    for x,y in itertools.product((a,-a,1,-1,Q(0),Q(1,7)),(1,-1,Q(1,5),0)):
        d=Q(0)
        for n,t in enumerate([y,x]+[0]*10):
            f=h*d+a*t
            d=a*d-t
            if n>=2:
                assert d==-a**(n-1)*(x+a*y)
                assert (f==0)==(x+a*y==0)
            if n==1 and x==-a and y==1:assert f==-1
for p in range(2,34):check(p)
print('32 parameters, 768 one-port sequences, reversed order, detuning, two-port budget and revival PASS')
for p in range(2,25):
    lp,lm=Q(p-2,p**3),Q(1,p**2)
    cp,cm=1-2*lp,1-2*lm
    assert cp-cm==Q(4,p**3)
    for data in itertools.product((-1,0,1),repeat=4):
        x,y,u,v=map(Q,data)
        a,b=[],[]
        for n in range(9):
            a.append((x+u)/2)
            b.append((x-u)/2)
            x,y=cp*x-2*y,2*lp*(1-lp)*x+cp*y
            u,v=cm*u-2*v,2*lm*(1-lm)*u+cm*v
        for j in range(7):
            assert a[j+2]+a[j]==(cp+cm)*a[j+1]+(cp-cm)*b[j+1]
            assert b[j+2]+b[j]==(cp+cm)*b[j+1]+(cp-cm)*a[j+1]
        assert any(a[:4]) or not any(a+b)
print('1863 unscaled recurrence controls PASS')
print('256 fixed-energy circle cases with delayed inlet and weighted duration PASS')
