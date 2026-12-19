from fractions import Fraction as Q

def coefficients(p):
    t = Q(1, p)
    lam = t*t*(1-t)
    a = 1-8*lam*(1-lam)
    k = 16*lam*(1-lam)*(1-2*lam)**2
    assert a*a+k == 1 and 0 < a < 1 and 0 < k < 1
    return a, k

# Coordinates u = beta*x, r = y (so no floating point sqrt is needed).
def step(a, k, x, y):
    d = a*x-y
    v, w, e = a*d, k*x+a*y, k*d
    assert k*x*x+y*y == k*v*v+w*w+e*e
    return v, w, e

count = 0
for p in range(2, 65):
    a, k = coefficients(p)
    x, y, e = step(a, k, Q(1), a)
    assert (x,y,e) == (0,1,0)
    x,y,e = step(a,k,x,y)
    assert (x,y,e)==(-a,a,-k)
    assert k*a*a+a*a+k*k==1
    assert step(a,k,Q(1),-a)[2] == 2*a*k
    for s in range(-3,4):
        for r in range(-3,4):
            x,y = Q(s,3),Q(r,3)
            u,v,e1 = step(a,k,x,y)
            _,_,e2 = step(a,k,u,v)
            assert (e1==e2==0) == (x==y==0)
            count += 1
    # Incoming competitor bins are zero. No externally inserted pulses.
    for init in [(Q(1), a), (Q(1),Q(0)), (Q(1),-a)]:
        x,y=init
        total=k*x*x+y*y
        emitted=Q(0)
        for n in range(25):
            x,y,e=step(a,k,x,y)
            emitted+=e*e
            assert k*x*x+y*y+emitted==total

print('exact two-round controls:', count)
for p in (16,64,256,1024,4096):
    a,k=coefficients(p)
    print('P',p,'P² loss',float(p*p*k),'P⁴ competing energy',float(p**4*k*k))
print('PASS: exact recurrence and all finite controls; printed limits are numerical illustrations only')
