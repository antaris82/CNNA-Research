"""Exact arithmetic checks and finite numerical controls for BALANCE and SCALE."""
from fractions import Fraction as F
from itertools import combinations
from math import asin, cos, fsum, pi, sqrt


def mu(q, m):
    return F(m - q, q * (m - 1))


def balances(bound):
    count = 0
    for q in range(2, bound + 1):
        choices = []
        for m in range(q + 1, 2 * q):
            l, rem = divmod((q - 1) * m**2, q * (q - 1) - (m - q)**2)
            if rem:
                continue
            x = mu(q, m)
            assert m < l and x == mu(m, l)
            assert q*l % (m*m) == 0 and l >= 3*m and 2*F(1, l) < x
            choices.append((m, l))
        assert choices[-1] == (2*q - 1, (2*q - 1)**2)
        assert mu(q, 2*q - 1) == F(1, 2*q)
        count += len(choices)
    return count


def parameters(q, m, l):
    u, v, r = mu(q, m), mu(m, l), F(q-1, q)
    P, Q = 8*u*(1-u), 8*v*(1-v)
    A = r*F(m-1, m)
    B, C = P + Q - r*r*P*Q/2, (1-r*r)*P*Q
    return A, P, B, C


def signal(q, m, l):
    A, P, B, C = map(float, parameters(q, m, l))
    plus = (B + sqrt(B*B - 4*C))/2
    minus = C/plus
    eta = (P - minus)/(plus - minus)
    fast, slow = (2*asin(sqrt(t/2)) for t in (plus, minus))
    def read(j):
        return 1-A + A*(eta*cos(j*fast) + (1-eta)*cos(j*slow))
    return read, fast, slow


def exact_crest(q, m, l):
    A, P, B, C = parameters(q, m, l)
    read, f, _ = signal(q, m, l)
    # Represent T_j(1-z) by a+b*z modulo z^2-B*z+C.
    x, y = F(1), F(0)
    a, b = F(1), F(-1)
    prev, now = F(1), 1-A*P
    for j in range(1, 8*q + 1):
        x, y, a, b = a, b, 2*(a+b*C)-x, 2*(b-a-b*B)-y
        after = 1-A + A*(a+P*b)
        assert abs(float(after)-read(j+1)) < 1e-12
        if prev < now >= after:
            return j, abs(j*f-2*pi)
        prev, now = now, after
    raise ArithmeticError("finite test cap exceeded")


def sample(q, m, l):
    read, f, s = signal(q, m, l)
    N = next(j for j in range(1, 8*q+1) if read(j-1) < read(j) >= read(j+1))
    w = (m-q)*l / (m*(l-q))
    # Finite diagnostics, not analytical constants in the proof.
    assert abs(N*f-2*pi) < f/2 + 20/q
    for h in (1, 3):
        for phase in (0, 0.6, pi/2, pi):
            n = round(phase/s)
            v = [read(j) for j in range(n, n+h*N)]
            mean = fsum(v)/len(v)
            var = fsum((x-mean)**2 for x in v)/len(v)
            assert abs(mean-(1-w)*cos(n*s)) < 14/sqrt(q)
            assert abs(var - w*w/2) < 14/sqrt(q)
    return N, var


if __name__ == "__main__":
    print("Balanced triples, 2 <= q <= 512:", balances(512))
    rows = [exact_crest(*args) for args in combinations(range(2, 20), 3)]
    print("Exact first crests:", len(rows))
    total = 0
    for q in (32, 128, 512, 2048, 8192):
        pairs = [(q+1,q+2), (q+1,q+3), (q+2,q+3), (q+1,2*q),
                 (2*q,2*q+1), (2*q,4*q), (2*q-1,(2*q-1)**2)]
        for m, l in pairs:
            N, var = sample(q, m, l)
            total += 8
            if q == 8192:
                print(q, m, l, "first crest", N, "variance at pi over 3 windows", f"{var:.7f}")
    print("Numerical mean and variance tests:", total)
