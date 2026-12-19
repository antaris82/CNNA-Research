"""Rational check of the nested Lie bracket on radial spans, adapted from connected_control."""
from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x, t, y):
    z = x.copy()
    for i, v in y.items():
        z[i] = z.get(i, 0) + t * v
        if not z[i]:
            del z[i]
    return z


def span(sites, widths):
    # A branch ending at child c carries its edge at key (c,0).
    # At unaddressed c retain every radial difference from 2 to N.
    N = max(widths)
    weights = {0: F(1), N: F(1, N-1)}
    weights.update({k: F(1, k*(k-1)) for k in range(2, N)})

    def dot(x, y):
        return sum((weights[i[1]]*v*y[i] for i, v in x.items() if i in y), F())

    @lru_cache(None)
    def profile(c, p):
        y = {(c, 0): F(1)}
        if c in sites:
            for i in range(p):
                y = add(y, F(1, p), profile(c+(i,), p))
        else:
            y.update({(c, k): F(1) for k in range(p, N+1)})
        return y

    def child_columns(a, p, m):
        out = []
        for i in range(p):
            c = a+(i,)
            if c in sites:
                out.extend(sector(c, m))
            else:
                out.extend({(c, k): F(1)} for k in range(2, m))
        return out

    @lru_cache(None)
    def sector(a, p):
        out = child_columns(a, p, p)
        z = profile(a+(0,), p)
        for i in range(1, p):
            v = profile(a+(i,), p)
            out.append(add(z, -i, v))
            z = add(z, 1, v)
        return out

    keys = [(a+(i,),k) for a in sites for i in range(N)
            for k in weights if k==0 or a+(i,) not in sites]
    vectors = [{key:F(1)} for key in keys]

    def proj(basis):
        norm = [dot(x,x) for x in basis]

        def P(x):
            y = {}
            for v,w in zip(basis,norm):
                c = dot(v,x)
                if c:
                    y = add(y,c/w,v)
            return y
        return P

    def times(A,x):
        y = {}
        for k,r in x.items():
            y = add(y,r,A[k])
        return y

    def comm(A,B):
        return {k:add(times(A,B[k]),-1,times(B,A[k])) for k in keys}

    def letter(a,p):
        D,E = proj(sector(a,p)),proj(child_columns(a,p,p+1))
        skew = {k:add(D(E(x)),-1,E(D(x))) for k,x in zip(keys,vectors)}
        e = {(a+(0,),0):F(1)}
        d = D(e)
        return skew,add(d,-1,E(d))

    q,m,l,h = widths
    (A,H),(B,K),(C,_) = [letter(a,p) for a,p in zip(sites,widths)]
    R = comm(B,C)
    M = comm(R,comm(comm(A,B),comm(B,R)))
    mu,nu,xi = (F(1,p*p) for p in (q,m,l))
    rho,sigma = F(q-1,q),F(m-1,m)
    factor = sigma*mu*nu**2*(1-nu)**2*xi*(1-xi)
    assert any(M.values())
    for k,x in zip(keys,vectors):
        rhs = add(add({},factor*dot(H,x),K),-factor*dot(K,x),H)
        assert M[k]==rhs,(q,k,M[k],rhs)
    return len(keys)


if __name__ == '__main__':
    total = sum(span(((),(0,),(0,0)),tuple(range(q,q+4))) for q in range(2,7))
    print("PASS",total,"exact columns for the nested Lie bracket at five consecutive chains")
