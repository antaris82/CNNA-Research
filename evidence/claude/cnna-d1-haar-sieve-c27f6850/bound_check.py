# Claude, independent exact check for Paper D1 (c27f6850). Standard library only.
from fractions import Fraction as F
def err(S, N):
    r = F(1)
    for q in S: r *= 1 - F(1, q**N)
    return 1 - r
def tau(q, N): return (q-1)*sum(F((q-1)*q**n, ((q-1)*q**n)**2) for n in range(N))
cases = 0
for Y in range(1, 11):
    A = list(range(2, Y+1))
    for N in range(2, 7):
        for m in range(1 << len(A)):
            S = [a for i, a in enumerate(A) if m >> i & 1]
            rho = H = F(1)
            for q in S: rho *= 1 - F(1, q); H *= tau(q, N)
            e = 1 - rho*H
            assert e == err(S, N) and 0 <= e <= F(1, 2**(N-1))*(1 - F(1, Y)); cases += 1
for Y in range(1, 300): assert err(range(2, Y+1), 2) == (1 - F(1, Y))/2
assert all(err([2], N) == F(1, 2**(N-1))*(1 - F(1, 2)) for N in range(2, 20))
print("PASS", cases, "selections: identity and the sharper bound 2^(1-N)(1-1/Y); equality for S={2} and, at N=2, for S={2..Y}")
