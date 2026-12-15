from fractions import Fraction as Q
from itertools import product

def prefix(x,y):
    return next((i for i,(a,b) in enumerate(zip(x,y)) if a!=b),len(x))

def rate(q,n):
    return (q-1)*q**n

def jump(q,k):
    return Q((q-1)*(q**(2*k+1)+1),q+1)

checks=0
for q in range(2,6):
    for N in range(1,4):
        words=list(product(range(q),repeat=N))
        mass=Q(1,q**N)
        def op(f,x):
            return sum(mass*jump(q,prefix(x,y))*(f(x)-f(y)) for y in words if y!=x)
        assert all(op(lambda _:1,x)==0 for x in words)
        for n in range(N):
            def detail(x):
                if any(x[:n]):
                    return 0
                return (1,-1)[x[n]] if x[n]<2 else 0
            for x in words:
                assert op(detail,x)==rate(q,n)*detail(x)
                checks+=1
        # The same telescoping begins with 1 and works for any nonincreasing cut factors.
        rho=[Q(1)]+[1/(1+Q(rate(q,n))) for n in range(N)]
        weights=[rho[j]-rho[j+1] for j in range(N)]
        assert all(a>=0 for a in weights)
        assert sum(weights)+rho[-1]==1
        for n in range(N):
            assert sum(weights[n+1:])+rho[-1]==rho[n+1]
print(f'{checks} exact finite-cylindrical eigen-equations; constant and convex-average controls passed')
