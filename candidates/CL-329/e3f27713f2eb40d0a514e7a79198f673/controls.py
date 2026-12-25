from fractions import Fraction as F
from itertools import product

def step(state, i, a, beta):
    r,d,h,y,u=state
    k=u*i; cos=(1-k*k)/(1+k*k); sin=2*k/(1+k*k)
    rc=cos*r-sin*h; hc=sin*r+cos*h
    y1=beta*hc+a*y; drive=a*hc-beta*y
    f=beta*drive+a*i; h1=a*drive-beta*i
    out=(d,rc,h1,y1,u)
    assert sum(z*z for z in state)+i*i==sum(z*z for z in out)+f*f
    return out, f, r*r-rc*rc

params=sorted({F(n,d) for d in range(2,13) for n in range(-d+1,d) if n})
checks=0; tail_cases=0
for v in params:
    a=(1-v*v)/(1+v*v); q=2*v/(1+v*v)
    assert a*a+q*q==1 and a>0 and q!=0
    assert step((q,q,F(0),F(0),F(1)),F(0),a,q)==((q,q,F(0),F(0),F(1)),F(0),F(0))
    initial=(q,q,F(0),F(0),F(1))
    x,f,deb=step(initial,F(1),a,q)
    assert f==a*(1+q*q)>0 and deb==q*q>0
    assert x[0]==q and x[1]==0 and x[2]==-q**3 and x[3]==q*q and x[4]==1
    y,g,deb2=step(x,F(-1),a,q)
    assert g==-(a*(1+q*q)+q**4)<0 and deb2==q*q-q**6>0
    assert sum(z*z for z in initial)+2==2*q*q+3==sum(z*z for z in y)+f*f+g*g
    th=f*f/2;assert 0<th<f*f<g*g
    z0,f0,_=step((q,F(0),F(0),F(0),F(1)),F(1),a,q)
    assert z0[0]==0
    _,g0,deb0=step(z0,F(-1),a,q)
    assert g0==-(q**4+a)<0 and deb0==-q**6<0
    checks+=12
    for tail in product([F(-2),F(-1,3),F(0),F(1,2),F(2)],repeat=3):
        st=y; records=[g,f]; energy=sum(z*z for z in initial)+2
        for i in tail:
            st,new,_=step(st,i,a,q)
            records=[new]+records
            energy+=i*i
            assert records[-2:]==[g,f] and sum(z*z for z in st)+sum(r*r for r in records)==energy
            checks+=1
        tail_cases+=1
print('exact rational coupling fixtures',len(params))
print('three-sample arbitrary later-tail fixtures',tail_cases)
print('exact combined control checks',checks)
print('signed second debit, donor-off negative control, silent, no overwrite and total conservation PASS')
