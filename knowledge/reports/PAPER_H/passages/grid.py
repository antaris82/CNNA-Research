"""Finite two-site comparisons on a radial Gram space, using exact fractions."""
from fractions import Fraction as F
from functools import lru_cache

N = 7
if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x, a, y):
    out = x.copy()
    for i, t in y.items():
        out[i] = out.get(i, 0) + a*t
        if not out[i]:
            del out[i]
    return out


# A site-0 edge labelled zero enters site 1. Its tails are expanded there.
# Other tails use the orthogonal basis R(k)-R(k+1), ending with R(N).
gram = {}
for site in (0, 1):
    for i in range(N):
        gram[site,i,0] = F(1)
        if site == i == 0:
            continue
        for k in range(2, N+1):
            gram[site,i,k] = F(1,k-1) - (F(1,k) if k < N else 0)


def dot(a,b):
    return sum((x*gram[i]*b[i] for i,x in a.items() if i in b), F())


def unit(site,i,k=0):
    return {(site,i,k): F(1)}


def profile(site,i,p):
    x = unit(site,i)
    if site == i == 0:
        for j in range(p):
            x = add(x, F(1,p), profile(1,j,p))
        return x
    return add(x, 1, {(site,i,k): F(1) for k in range(p,N+1)})


def child(site,i,m):
    if site == i == 0:
        return sector(1,m)
    return [unit(site,i,k) for k in range(2,m)]


def sector(site,p):
    cols = [b for i in range(p) for b in child(site,i,p)]
    h = profile(site,0,p)
    for i in range(1,p):
        w = profile(site,i,p)
        cols.append(add(h, -i, w))
        h = add(h, 1, w)
    return cols


def mirror(cols):
    for j,c in enumerate(cols):
        assert dot(c,c) > 0 and not any(dot(c,b) for b in cols[:j])
    data = [(c,F(-2)/dot(c,c)) for c in cols]
    def apply(x):
        y = x
        for c,r in data:
            t = dot(c,x)
            if t:
                y = add(y, t*r, c)
        return y
    return apply


@lru_cache(None)
def turn(site,p,m):
    D = mirror(sector(site,p))
    E = mirror([b for i in range(p) for b in child(site,i,m)])
    return lambda x: D(E(x))


def layers(q):
    for p in range(q,N):
        for m in range(p+1,N+1):
            yield p,m


def rows(q,x,e,r,start,h):
    total = 0
    for p,m in layers(q):
        y = turn(0,p,m)(x)
        mu = F(m-p,p*(m-1))
        v = -r+F(4,p)-F(2,p*p)+4*mu*(r-1)
        assert dot(y,e) == v and dot(y,y) == 1
        assert abs(v - (-1)**(h+1)) <= F(4,start)+F(8,start-1)
        assert sum(y.get((0,i,0),0) for i in range(N)) == 1
        total += 1 + rows(m,y,e,v,start,h+1)
    return total


def orders():
    basis = [unit(*i) for i in gram]
    e = unit(0,0)
    tie = checks = 0
    for p,m in layers(2):
        A,B = turn(0,p,m),turn(1,p,m)
        diff = add(B(A(e)),-1,A(B(e)))
        c = -2*F(p-1,p)**2
        assert all((1,i,0) not in diff for i in range(p))
        assert dot(diff,diff) == 4*c*c/p*(F(1,p-1)-F(1,m-1)) > 0
        # The next edge of label 0 below the first lower child.
        read = sum(diff.get((1,0,k),0)*(F(1,k)-(F(1,k+1) if k<N else 0))
                   for k in range(2,N+1))
        assert read == -2*c/p*(F(1,p)-F(1,m))
        tie += 1
        for t,k in layers(m):
            C = turn(0,t,k)
            for x in basis:
                assert C(B(x)) == B(C(x))
                checks += 1
    return tie,checks


def coefficients(p,m,t):
    mu = F(m-p,p*(m-1))
    A = F((p-1)**2,p**2)/(1-mu)
    c,cn = F(1),2*mu-1
    d,dn = F(1),4*mu-1
    for _ in range(t):
        c,cn = cn,(4*mu-2)*cn-c
        d,dn = dn,(4*mu-2)*dn-d
    return A,c,d


def powers():
    count = 0
    e = unit(0,0)
    for p,m in layers(2):
        for u,v in layers(m):
            x = e
            for i in range(1,5):
                x = turn(0,p,m)(x)
                P = F(m-p,p*(m-1))
                Q = F(v-u,u*(v-1))
                G,a,_ = coefficients(p,m,i)
                r = 1+G*(a-1)
                assert dot(e,x) == r
                y = x
                for j in range(1,6):
                    y = turn(0,u,v)(y)
                    A,c,d = coefficients(u,v,j)
                    b = 1+A*(c-1)+d*(r-1)
                    assert dot(y,e) == b and dot(y,y)==1
                    assert abs(b-(-1)**(i+j)) <= F(4,p)-F(2,p*p)+12*(i*i*P+j*j*Q)
                    count += 1
    return count


def crossings():
    count = 0
    e = unit(0,0)
    for p in list(range(2,129)) + [256,512,1024,4096,16384]:
        rho = F(p-1,p)
        if p<N:
            y = turn(0,p,p+1)(e)
            assert sum(y.get((0,i,0),0)**2 for i in range(1,p)) == 4*rho**3/p
        for threshold,coef in ((1-rho*rho,2),(4*rho**3/p,4)):
            x = e
            # Rational first crossings. For the small cases also use Gram projection.
            A = F(p-1,p+1)
            c,cn = F(1),F(2,p*p)-1
            for t in range(1,2*p+1):
                c,cn = cn,(F(4,p*p)-2)*cn-c
                if p<N:
                    x = turn(0,p,p+1)(x)
                    assert 2*(1-dot(e,x)) == 2*A*(1-c)
                if t%2 == 0 and 2*A*(1-c)>=threshold:
                    if p>=16:
                        assert (t-4)**2 <= F(coef*p,4) <= (t+4)**2
                    count += 1
                    break
            else:
                raise ArithmeticError("unreached threshold")
    return count


if __name__ == "__main__":
    tie,checks = orders()
    total = 0
    for q in range(2,N):
        for j in range(q):
            e = unit(0,j)
            total += rows(q,e,e,F(1),q,0)
    print(f"PASS {checks} commuting columns, {tie} same-layer witnesses, {total} returns")
    print(f"PASS {powers()} powered returns, {crossings()} first even crossings")
