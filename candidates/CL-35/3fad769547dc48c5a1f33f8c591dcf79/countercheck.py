from fractions import Fraction as Q
from itertools import product

def fixture(q, n):
    words = list(product(range(q), repeat=n))
    mu = Q(1, q**n)
    def common(a, b):
        return next((k for k in range(n) if a[k] != b[k]), n)
    J = [[Q(0) if a == b else
          Q((q-1)*(q**(2*common(a, b)+1)+1), q+1)
          for b in words] for a in words]
    def E(j, f):
        return [sum((f[b] for b, w in enumerate(words) if a[:j] == w[:j]), Q(0)) /
                q**(n-j) for a in words]
    def eig(j):
        return 0 if j == 0 else (q-1)*q**(j-1)
    def op(f):
        return [mu*sum((J[a][b]*(f[a]-f[b]) for b in range(len(f))), Q(0))
                for a in range(len(f))]
    def spectral(f):
        X = [E(j, f) for j in range(n+1)]
        return [sum((eig(j)*(X[j][a]-X[j-1][a]) for j in range(1,n+1)), Q(0))
                for a in range(len(f))]
    def energy(f):
        return mu*mu*sum((J[a][b]*(f[a]-f[b])**2 for a in range(len(f))
                         for b in range(len(f))), Q(0))/2
    checks = 0
    for i in range(len(words)):
        f = [Q(a == i) for a in range(len(words))]
        assert op(f) == spectral(f)
        assert energy(f) == mu*sum((a*b for a,b in zip(f,op(f))),Q(0))
        checks += 2
        for t in (Q(0), Q(1, 3), Q(1), Q(7, 2)):
            rho = [1/(1+t*eig(j)) for j in range(n+1)]
            ws = [rho[j]-rho[j+1] for j in range(n)] + rho[-1:]
            assert sum(ws)==1 and min(ws)>=0
            X = [E(j, f) for j in range(n+1)]
            u = [sum((ws[j]*X[j][a] for j in range(n+1)),Q(0)) for a in range(len(f))]
            assert min(u)>=0 and all(x+t*y==z for x,y,z in zip(u,op(u),f))
            checks += 2
    f = [Q((7*a)%11 - 5, 3) for a in range(len(words))]
    g = [max(Q(0), min(x,Q(1))) for x in f]
    assert energy(g) <= energy(f)
    return checks+1

print(sum(fixture(q,n) for q in range(1,5) for n in range(4)),
      "exact checks over arities 1..4 and depths 0..3")
