from fractions import Fraction as F
from itertools import product
import math

def exact_controls():
    xs=[]
    count=0
    k=F(99,100)
    vals=[F(1,2),F(2,3),F(1),F(3,2),F(2)]
    for U,V,g in product(vals,repeat=3):
        A,B=g*V,U/g
        E,P=(U+V)/2,(U-V)/2
        E2,P2=(A+B)/2,(A-B)/2
        d,h=E-E2,P-P2
        assert E*E-P*P==E2*E2-P2*P2
        assert d*(E+E2)==h*(P+P2)
        assert abs(P+P2)<=k*(E+E2)
        assert abs(d)<=k*abs(h)
        if U>A:
            assert B>V and h>0
        elif U<A:
            assert B<V and h<0
        else:
            assert B==V and h==0
        xs.append((d,h)); count+=5
    for i,j in product(range(len(xs)),repeat=2):
        d1,h1=xs[i]; d2,h2=xs[j]
        w=F(2,7)
        D=w*d1+(1-w)*d2; H=w*h1+(1-w)*h2
        U=w*max(h1,0)+(1-w)*max(h2,0)
        V=w*max(-h1,0)+(1-w)*max(-h2,0)
        margin=(1-k)*(U+V)-2*min(U,V)
        assert H==U-V
        assert abs(D)<=k*(U+V)
        assert abs(H)-abs(D)>=margin
        if margin>0:
            assert abs(H)>abs(D)
            b,c=(abs(H)-D)/2,(abs(H)+D)/2
            assert b>0 and c>0
            assert c-b==D
        eps=F(1,101)
        dobs=D+eps; hobs=H-eps
        assert abs(H)-abs(D)>=abs(hobs)-abs(dobs)-2*eps
        count+=4
    # A mode-wise obstruction alone does not imply an aggregate obstruction.
    d1,h1=F(1,4),F(3,4); d2,h2=F(1,4),F(-3,4)
    assert abs(d1)<abs(h1) and abs(d2)<abs(h2)
    assert abs((h1+h2)/2)<abs((d1+d2)/2)
    print("EXACT_RATIONAL_PASS",count+2)

def rotor(P):
    lam=F(P-1,P**3)
    a=1-8*lam*(1-lam)
    m=math.sqrt(1-float(a*a))
    return float(a),m

def spectral(P1,P2,K,k):
    a,m=rotor(P1); b,n=rotor(P2)
    def mode(a,m,k):
        c=a*math.cos(k); p=a*math.sin(k)
        w=math.acos(c); e=math.sin(w)
        return (w,e,p,m/e*math.cos(k))
    def pair(k):return mode(a,m,k),mode(b,n,K-k)
    x,y=pair(k); goal=x[0]+y[0]
    phase=math.atan2(b/n*math.sin(K),a/m+b/n*math.cos(K))
    lo,hi=phase-math.pi,phase
    assert phase<k<phase+math.pi
    for _ in range(85):
        mid=(lo+hi)/2
        u,v=pair(mid)
        if u[0]+v[0]>goal:lo=mid
        else:hi=mid
    u,v=pair((lo+hi)/2)
    d=(x[1]+y[1])-(u[1]+v[1])
    h=(x[2]+y[2])-(u[2]+v[2])
    cap=max(a,b)
    assert abs((u[0]+v[0])-goal)<2e-12
    assert x[2]/x[1]>y[2]/y[1] and u[2]/u[1]<v[2]/v[1]
    assert abs((d*(x[1]+y[1]+u[1]+v[1]))-h*(x[2]+y[2]+u[2]+v[2]))<3e-12
    assert abs(d)<=cap*abs(h)+2e-12
    for A,M,z in [(a,m,x),(b,n,y),(a,m,u),(b,n,v)]:
        assert abs(math.atan2(1,A/M*z[3])-z[0])<3e-12
    return d,h,(1-cap)*abs(h),x[0]-u[0],v[0]-y[0]

def spectral_controls():
    for P1,P2 in [(16,8),(8,16)]:
        zs=[]
        for i,j in product(range(21),repeat=2):
            K=.49+.001*i
            k=.455+.0045*j
            z=spectral(P1,P2,K,k)
            assert z[1]>0 if P1>P2 else z[1]<0
            zs.append(z)
        mean=lambda k:sum(z[k] for z in zs)/len(zs)
        dd,hh=mean(0),mean(1)
        print("SPECTRAL GRID",P1,P2,len(zs),"h_range",min(z[1] for z in zs),max(z[1] for z in zs),
            "mean_d_h",dd,hh,"actual_margin",abs(hh)-abs(dd),"cert_cap_margin",mean(2),
            "phase_loss_gain",mean(3),mean(4))
    for scale in [1,2,4,8]:
        P1,P2=16*scale,8*scale
        z=spectral(P1,P2,.5,.5)
        print("FIXED_K_REFINEMENT",P1,P2,*z[:3])
        alpha=math.acos(rotor(P1)[0])
        z=spectral(P1,P2,2*alpha,2*alpha)
        print("SCALED_K_REFINEMENT",P1,P2,*z[:3])
    print("SPECTRAL_NUMERIC_PASS",2*441+8)
exact_controls()
spectral_controls()
