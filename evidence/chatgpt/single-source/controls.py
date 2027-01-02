from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

def rotate(m, x, y):
    b = (y + 2*m*x - m*m*y)/(1+m*m)
    a = x - m*(b+y)
    assert a*a+b*b == x*x+y*y
    return a,b

def trial(k, t, ra, rb, da, db, n, noise=Q(0), order=(0,1), delay=0, lag=0):
    # Negative indices stand for distances before the contact. Index -1 is the mouth.
    z = {(0,'o',-2-delay):t, (0,'m',0):noise, (0,'r',0):ra, (1,'r',0):rb,
         (0,'s',-3):noise}
    E = sum(v*v for v in z.values())
    record = []
    for j in range(n):
        def read(i,c,u=0):
            return z.get((i,c,u),Q())
        z[0,'o',-2],z[1,'o',-3-lag] = rotate(k,read(0,'o',-2),read(1,'o',-3-lag))
        w = {(i,c,u+int(c in ('s','o'))):v for (i,c,u),v in z.items()}
        for i in order:
            h,g = [da,db][i]
            l,m,r,v = read(i,'o',-1),read(i,'m'),read(i,'r'),read(i,'s',-1)
            a,b = rotate(h,l,m)
            c,y = rotate(g*m,r,v)
            w[i,'o',0], w[i,'m',0], w[i,'r',0], w[i,'s',0] = a,b,c,y
            assert l*l-a*a == b*b-m*m
            assert r*r-c*c == y*y-v*v
        assert sum(v*v for v in w.values()) == E
        record.append(tuple(tuple(w[i,c,0] for c in ('m','r','s','o')) for i in range(2)))
        z = {p:v for p,v in w.items() if v}
    return record

def events(history):
    result=[]
    for j in range(1,len(history)-1):
        for i in (0,1):
            m,r,_,_ = history[j][i]
            _,u,y,_ = history[j+1][i]
            if history[j-1][i][0]==0 and m*m>0 and y*y>0 and r*r-u*u==y*y:
                result.append((i,j+1))
    return result

sensors=[(Q(1),Q(1)),(Q(2),Q(1)),(Q(3),Q(2)),(Q(-1,2),Q(2,3))]
count = 0
for k,t,a,b in product(map(Q,[-2,-1,0,1,2,Q(1,2),Q(21,50)]),map(Q,[0,1,-1,Q(1,2)]),sensors,sensors):
    args = (k,t,Q(1),Q(2),a,b,7)
    h = trial(*args)
    assert h == trial(*args,order=(1,0))
    assert events(h) == ([] if not t else [(0,2)] if k==0 else [(1,3)] if k*k==1 else [(0,2),(1,3)])
    altered = trial(k,t,Q(3),Q(2),sensors[3],b,7,Q(1,100))
    assert all(x[1]==y[1] for x,y in zip(h,altered))
    count+=1
print(count,'source cases, both orders, and remote controls')
h = trial(Q(2),Q(1),Q(1),Q(2),sensors[1],sensors[2],5)
for j,i in [(1,0),(2,1)]:
    print('material',h[j][i][0], 'line',h[j+1][i][2], 'debit',h[j][i][1]**2-h[j+1][i][1]**2)
# Stability under perturbations at fixed geometry and constant optical drive parameters.
for a in sensors:
    args = (Q(2),Q(1),Q(1),Q(2),a,sensors[2],10)
    h = trial(*args)
    rho=abs((1-a[0]**2)/(1+a[0]**2))
    for delta in [Q(1,10), Q(1,100), Q(-1,1000)]:
        other = trial(*args,noise=delta)
        for j,(u,v) in enumerate(zip(h,other)):
            assert abs(u[0][0]-v[0][0]) == abs(delta)*rho**(j+1)
            assert abs(u[0][2]-v[0][2]) <= abs(delta)*(1+2*abs(a[1])/(1-rho))
print('perturbation controls passed')

def perturb(a,b,noise,lag=0,delay=0,n=12):
    return trial(Q(2),Q(1),Q(1),Q(2),a,b,n,noise,delay=delay,lag=lag)

base, other = sensors[1], sensors[2]
z = perturb(base,other,Q())
for j in range(1,5):
    later = perturb(base,other,Q(),delay=j,n=12+j)
    assert later[j:] == z
    delayed = perturb(base,other,Q(),lag=j,n=12+j)
    assert [w[1] for w in delayed[j:]] == [w[1] for w in z]
    assert [w[0] for w in delayed[:12]] == [w[0] for w in z]

def defect(traces,i,power):
    return [w[0][i][2]**power-w[1][i][2]**power-w[2][i][2]**power+w[3][i][2]**power
            for w in zip(*traces)]

for e in (Q(1,10),Q(1,100),Q(1,1000)):
    a = (base[0]+e,base[1]+e)
    b = (other[0]-e,other[1]+e)
    common = [perturb(a,other,e),perturb(a,other,Q()),perturb(base,other,e),z]
    disjoint = [perturb(a,b,e),perturb(a,other,e),perturb(base,b,Q()),z]
    for power in (1,2):
        for i in (0,1):
            assert not any(defect(disjoint,i,power))
        f = defect(common,0,power)
        assert any(f)
        absolute = max(abs(x[0][2]**power-y[0][2]**power) for x,y in zip(common[0],z))
        print('delta',e,'power',power,'max change',float(absolute),'max mixed',float(max(map(abs,f))))
