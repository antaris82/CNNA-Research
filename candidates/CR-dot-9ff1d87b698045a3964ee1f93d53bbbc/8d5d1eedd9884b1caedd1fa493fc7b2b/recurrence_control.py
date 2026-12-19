from fractions import Fraction as Q
from math import gcd, isqrt
from random import Random


def sample(u, M, v, count):
    for _ in range(count):
        yield sum((a*b for a, b in zip(u, v, strict=True)), Q(0))
        u = [sum((a*b for a, b in zip(u, col, strict=True)), Q(0)) for col in zip(*M)]


def certificate(poles, terms):
    if not poles:
        if any(terms):
            raise ValueError("unannihilated remainder")
        return Q(0)
    q, *tail = poles
    if q == 1:
        raise ValueError("singular gain")
    filtered = [b-q*a for a, b in zip(terms, terms[1:])]
    return (certificate(tail, filtered)+terms[0])/(1-q)


def backsolve(M, v):
    d = len(v)
    y = [Q(0)]*d
    for i in reversed(range(d)):
        y[i] = (v[i]+sum((M[i][j]*y[j] for j in range(i+1, d)), Q(0)))/(1-M[i][i])
    return y


def main():
    rng = Random(213)
    checks = 0
    for d in range(1, 7):
        for _ in range(80):
            allowed = [Q(-2, 3), Q(-1, 3), Q(0), Q(1, 3), Q(1, 2), Q(3, 4)]
            M = [[rng.choice(allowed) if i == j else
                  Q(rng.randrange(-3, 4), 5) if i < j else Q(0) for j in range(d)] for i in range(d)]
            u = [Q(rng.randrange(-3, 4), 7) for _ in range(d)]
            v = [Q(rng.randrange(-5, 6), 11) for _ in range(d)]
            poles = [M[i][i] for i in range(d)]
            terms = list(sample(u, M, v, d+6))
            y = backsolve(M, v)
            assert certificate(poles, terms) == sum((a*b for a, b in zip(u, y, strict=True)), Q(0))
            checks += 1
    assert certificate([Q(1, 2), Q(1, 2)], [Q(n+1, 2**n) for n in range(8)]) == 4
    for poles, terms in [([Q(1)], [Q(1), Q(1)]), ([Q(1, 2)], [Q(1), Q(2)])]:
        try:
            certificate(poles, terms)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid input accepted")
    for p in range(2, 4098):
        C = p**3-p+1
        D = (p+1)**3-(p+1)+1
        assert gcd(p, (p-1)*C*D) == gcd(C, p*(p-1)*D) == 1
        squareclass = p*(p-1)*C*D
        assert isqrt(squareclass)**2 != squareclass
    print(f"{checks} exact triangular backsolve comparisons; repeated gain and 2 rejection controls; 4096 all-arity square-class checks: PASS")


if __name__ == "__main__":
    main()
