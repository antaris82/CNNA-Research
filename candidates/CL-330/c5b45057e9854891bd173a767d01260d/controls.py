from fractions import Fraction as F
from itertools import product

def sq(x):
    return sum(t*t for t in x)

def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))

def turn(k):
    k=F(k)
    return (1-k*k)/(1+k*k),2*k/(1+k*k)

def rotate(k,r,h):
    a,b=turn(k)
    return a*r-b*h,b*r+a*h

def step(st,i,a,b,reload):
    r,d,h,y,u=st
    rc,hc=rotate(u*i,r,h)
    y1=b*hc+a*y
    drive=a*hc-b*y
    f=b*drive+a*i
    h1=a*drive-b*i
    nn=(d,rc,h1,y1,u) if reload else (rc,d,h1,y1,u)
    assert sq(st)+i*i==sq(nn)+f*f
    return nn,f,r*r-rc*rc

values=[F(-2),F(-1),F(-1,3),F(0),F(1,4),F(1),F(3,2)]
chord=0
for q,r,u,v in product(values,repeat=4):
    d=sq(diff(rotate(q,u,v),rotate(r,u,v)))
    assert d*(1+q*q)*(1+r*r)==4*(q-r)**2*(u*u+v*v)
    assert d<=4*(q-r)**2*(u*u+v*v)
    chord+=1
routes=0
for z in [F(1,5),F(1,3),F(1,2),F(2,3)]:
    a,b=turn(z)
    for reload in [False,True]:
        for inputs in product(values,repeat=3):
            for perturb in [F(-1,10),F(0),F(1,10),F(1,3)]:
                ref=(F(1),b,F(0),F(0),F(1))
                test=(F(1)+perturb,b,F(0),F(0),F(1)-perturb)
                tin=(inputs[0],inputs[1]+perturb,inputs[2])
                cap=sum(abs(t) for t in ref+inputs)
                init=sum(abs(t) for t in diff(test+tin,ref+inputs))
                budget=F(0)
                written_ref=[];written_test=[]
                for j,(i,k) in enumerate(zip(tin,inputs)):
                    before=init+2*cap*budget
                    budget+=abs(test[4]*i-ref[4]*k)
                    after=init+2*cap*budget
                    test,f,deb=step(test,i,a,b,reload)
                    ref,g,dep=step(ref,k,a,b,reload)
                    written_test.append(f);written_ref.append(g)
                    full_test=test+tuple(written_test)+tin[j+1:]
                    full_ref=ref+tuple(written_ref)+inputs[j+1:]
                    assert sq(diff(full_test,full_ref))<=after*after
                    assert abs(f-g)<=after
                    m=max(sum(abs(t) for t in full_test),sum(abs(t) for t in full_ref),cap)
                    assert abs(deb-dep)<=2*m*(before+after)
                    routes+=1
weighted=0
for seq in product(values,repeat=4):
    for cut in range(5):
        tail=[(j,a) for j,a in enumerate(seq) if j>=cut]
        l1=sum(abs(a) for _,a in tail)
        w=sum((j+1)**2*a*a for j,a in tail)
        assert l1*l1<=F(2,cut+1)*w
        weighted+=1
for delta in [F(1,2**i) for i in range(1,65)]:
    k=1+delta
    residual,_=rotate(k,F(1),F(0))
    assert residual<0 and delta>0
    assert rotate(0,residual,F(1))[0]==residual
    assert rotate(F(-1),F(1),F(0))==(0,-1)
print('exact Cayley chord fixtures',chord)
print('exact finite route/contact/debit fixtures',routes)
print('exact weighted tail fixtures',weighted)
print('exact one-pulse overdrive controls',64)
print('total fixtures',chord+routes+weighted+64)
print('finite nonexponential bounds, phase-signed output, debit separation and tail moment controls PASS')
