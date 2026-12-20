import json
import math
import numpy as np
from scipy.sparse import diags
from scipy.sparse.linalg import expm_multiply


def weights(q):
    # Stable exact-integer rational form of the squared increments.
    return np.sqrt([1/8, 1/8] + [(2*j*j-1)/(j*j*(j+1)**2) for j in range(2, q)])


def checks():
    err = 0.0
    rows = 0
    for q in (3, 5, 9):
        w = weights(q)
        rho = 1-1/q
        g = np.zeros(q)
        g[0], g[2] = w[2], -w[0]
        g /= np.linalg.norm(g)
        assert abs(g@w) < 1e-14
        x = g.copy()
        for m in range(5):
            mask = x.reshape((-1, q))
            row_mean = np.repeat(mask.mean(axis=1), q)
            n = x@x
            uniform = row_mean@row_mean
            expected = g.sum()**2/q if m == 0 else rho**(2*(m-1))*w.sum()**2/q
            err = max(err, abs(n-rho**(2*m)), abs(uniform-expected))
            rows += 1
            x = np.kron(x, w)
    assert err < 1e-12
    chain = []
    for t in (0, 5, 20, 80):
        n = max(120, 8*t+60)
        k = diags([np.ones(n-1), -np.ones(n-1)], [-1, 1], format='csr')
        for r in (0, 5):
            init = np.zeros(n); init[r] = 1
            v = expm_multiply(t*k, init)
            p = v*v
            assert abs(p.sum()-1) < 2e-12
            mean = np.arange(n)@p
            assert mean <= r+2*t+1e-10
            for q in (3, 10, 100, max(100, 4*t), max(100, (t+1)**2)):
                rho = 1-1/q
                retained = (rho**(2*np.arange(n)))@p
                assert 1-retained <= (1-rho*rho)*(r+2*t)+1e-10
                chain.append(dict(t=t,r=r,q=q,mean=float(mean),coordinate_mass=float(retained)))
    rng = np.random.default_rng(20261219)
    # Finite real compression and energy routing: no actual turn sequence numerically simulated.
    errors = []
    for n in (2, 5, 12):
        a = rng.normal(size=(n,n)); a = (a+a.T)/2; a /= np.linalg.norm(a,2)
        lam, u = np.linalg.eigh((np.eye(n)+a)/2)
        assert lam.min() >= -1e-13 and lam.max() <= 1+1e-13
        lam = np.clip(lam, 0, 1)
        route = np.vstack([np.sqrt(lam)[:,None]*u.T, np.sqrt(1-lam)[:,None]*u.T])
        assert np.linalg.norm(route.T@route-np.eye(n)) < 1e-12
        for _ in range(16):
            x = rng.normal(size=n); x /= np.linalg.norm(x)
            errors.append(abs(2*np.linalg.norm((route@x)[:n])**2-1-x@a@x))
    assert max(errors) < 1e-12
    return dict(explicit_tree_rows=rows, max_tree_error=err, chain_tests=len(chain), chains=chain,
                finite_effect_tests=len(errors), max_finite_effect_error=max(errors),
                limitation='Finite controls only; no infinite proof, native turn implementation, or physical measurement claimed.')


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2))
