from fractions import Fraction as Q


def gain(M, j, r):
    return r * (M-j)*(j+1) / M


def level(M, j, r):
    if j == 0:
        return r
    return gain(M, j, r) + gain(M, j-1, r)


levels = 0
for M in range(1, 150):
    r = Q(13, 17)
    c = 2*r/M
    assert level(M, M, r) == r
    assert gain(M, M-1, r) == r
    for j in range(M+1):
        assert level(M, j, r)-r == 2*r*j - c*j*j
        k = M-j
        assert (2*r*k)-(level(M, j+k, r)-level(M, j, r)) == c*k*(2*j+k)
        levels += 1
print(f"Exact vacuum-relative levels, endpoint and band-offset controls: {levels}")

rows = 0
for K in range(1, 257):
    M = K*K+3
    r = Q(5, 11)
    c = 2*r/M
    A = max((Q(j*K*(K-j), K+j) for j in range(1, K)), default=Q(0))
    t = K-A/K
    w = 2*r-c*t
    endpoint_w = 2*r-c*K
    assert w >= 0 and endpoint_w >= 0
    exact_best = c*A
    values = []
    for j in range(1, K+1):
        d = level(M, j, r)-r
        values.append(abs(d-w*j))
        assert abs(d-endpoint_w*j) <= c*K*K/4
        rows += 1
    assert max(values) == exact_best
    if K % 2 == 0:
        m = K//2
        e0 = (level(M,m,r)-r)-w*m
        e1 = (level(M,K,r)-r)-w*K
        assert 2*e0-e1 == r*K*K/M
        assert exact_best >= r*K*K/(3*M)
print(f"Rational prefix/optimal-rate controls: {rows} (analytical optimizer is not a Lean theorem).")
