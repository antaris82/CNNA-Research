"""Exact finite arithmetic cross-check, using the recurrence instead of Lean expressions."""
from fractions import Fraction as F

def analyzer(cells, q):
    now, past, oldest = cells
    u, v = past[0] + oldest[1], now[0] + past[1]
    area = past[0]*now[1] - past[1]*now[0]
    power = u*u + v*v - 2*q*u*v
    own = sum(e*e for e in past)*(u*u + v*v) - 2*sum(x*y for x,y in zip(past,now))*u*v
    return area, power, own

def emit(a, beta, flips, initial, n):
    f = a*a
    z = (beta,a*beta)
    if initial:
        z = z[::-1]
    out = []
    for _ in range(n):
        out.append(z)
        z = tuple(f*t for t in (z[::-1] if flips else z))
    return out

def norm(z):
    x,y = z
    return x*x+y*y

def gap(z):
    x,y = z
    return x*x-y*y

n_boundary = n_interior = n_singular = 0
for a,beta in [(F(3,5),F(4,5)),(F(5,13),F(12,13)),(F(24,25),F(7,25))]:
    assert a*a+beta*beta == 1
    r = a*a
    for flips in [False, True]:
        f,g = [emit(a,beta,flips,d,18) for d in [False,True]]
        for m in [0,1,2,7]:
            for q in [0,1,-1,r/2,r,r/2+F(1,1000)]:
                (h,e,x),(i,u,y) = [analyzer([s[m+1],s[m],(0,0)], q) for s in [f,g]]
                assert (h==0)==(not flips) and i == -h
                fac = lambda t: -r*(r+2) if flips else r*(r-2*t)
                assert e-u == fac(q)*gap(f[m])
                assert (e==u)==(not flips and q+q==r)
                n_singular += (e==u)
                assert x-y == norm(f[m])*fac(r)*gap(f[m]) != 0
                n_boundary += 1
            for n in [m,m+1,m+4,m+8]:
                x,y = [analyzer([s[n+2],s[n+1],s[n]], 0)[-1] for s in [f,g]]
                fac = r*r*((r+1)**2 if flips else 1-r*r)*(r*r-1)
                assert x-y == norm(f[n])*fac*gap(f[n]) != 0
                n_interior += 1
print(f"OK exact rational arithmetic. Boundary {n_boundary}, equal energies {n_singular}, interior {n_interior}.")
