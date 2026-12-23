from fractions import Fraction as F
from random import Random
rng=Random(287)
def mul(a,b):return(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def sc(k,a):return tuple(k*x for x in a)
def cj(a):return a[0],-a[1]
def norm(a):return sum(x*x for x in a)
def unit(k):return (1-k*k)/(1+k*k),2*k/(1+k*k)
def randunit():return unit(F(rng.randint(-6,6),rng.randint(1,8)))
def powc(z,n):
    r=(F(1),F(0))
    for _ in range(n):r=mul(r,z)
    return r
count=0
def check(v):
    global count
    assert v
    count+=1
for _ in range(1600):
    a,beta=randunit(); z,q=randunit(),randunit()
    r=a*a; n=rng.randrange(1,9)
    # amplitude coefficients omit common 1/sqrt(2). Energies have half factor.
    tags=[(sc(beta*a**k,powc(z,k)),sc(beta*a**k,powc(cj(z),k))) for k in range(n)]
    tags.append((sc(a**n,powc(z,n)),sc(a**n,powc(cj(z),n))))
    w=[(1-r)*r**k for k in range(n)]+[r**n]
    check(sum(w)==1)
    K=(F(0),F(0))
    for j,(u,v) in enumerate(tags):
        check(norm(u)==norm(v)==w[j])
        check(mul(cj(v),u)==sc(w[j],powc(z,2*j)))
        K=add(K,mul(cj(v),u))
    check(K==add(sum_complex:=tuple(sum(w[k]*powc(z,2*k)[i] for k in range(n)) for i in (0,1)),sc(w[n],powc(z,2*n))))
    mask=[j for j in range(n+1) if rng.randrange(2)] or [0]
    m=sum(w[j] for j in mask)
    if not m:continue
    ep=em=F(0);KA=(F(0),F(0));epp=emp=F(0);d=F(0)
    for j in mask:
        u,v=tags[j]
        KA=add(KA,mul(cj(v),u))
        plus,minus=norm(add(mul(q,u),v))/4,norm(sub(v,mul(q,u)))/4
        ep+=plus;em+=minus
        check(plus+minus==w[j])
        check(plus-minus==mul(q,mul(cj(v),u))[0])
        check(norm(sub(cj(v),u))==0)
        # actual perturbed denominator; independent signed perturbations.
        up=add(u,(F(rng.randint(-2,2),100),F(rng.randint(-2,2),100)))
        vp=add(v,(F(rng.randint(-2,2),100),F(rng.randint(-2,2),100)))
        d+=(norm(sub(up,u))+norm(sub(vp,v)))/2
        epp+=norm(add(mul(q,up),vp))/4;emp+=norm(sub(vp,mul(q,up)))/4
    check(ep+em==m)
    check(ep-em==mul(q,KA)[0])
    check(abs((ep-em)/m-mul(q,K)[0])<=2*(1-m))
    if d<m:
        check(epp+emp>0)
        check(m*((ep-em)/m-(epp-emp)/(epp+emp))**2<=4*d)
    if r>0 and z[1]:
        check((1-r+r*powc(z,2)[0])==1-2*r*z[1]*z[1]<1)
print(f'{count} exact rational predicates PASS')
