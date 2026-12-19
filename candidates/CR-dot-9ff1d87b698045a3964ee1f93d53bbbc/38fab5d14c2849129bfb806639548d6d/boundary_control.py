from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def controls(q):
    alphabet = range(q)
    b = 2
    table = {w: Q((13*w[0]+7*w[1]+w[0]*w[1]) % (q+5)-q, q+1)
             for w in product(alphabet, repeat=b)}

    def input_value(w):
        return table[w[:b]] if len(w) >= b else Q(sum(w), 3) - Q(1, 5)

    def layer(v, n):
        return [v+w for w in product(alphabet, repeat=n)]

    def mean(U, v, n):
        return sum((U(w) for w in layer(v, n)), Q(0))/q**n

    @lru_cache(maxsize=None)
    def boundary(v):
        return mean(input_value, v, max(0, b-len(v)))

    @lru_cache(maxsize=None)
    def harmonic(v):
        if not v:
            return boundary(v)
        return (harmonic(v[:-1])+(q-1)*boundary(v))/q

    def incoming(v):
        return harmonic(v[:-1])-harmonic(v) if v else Q(0)

    count = 0
    nonzero = 0
    for v in [()] + layer((), 1) + layer((), 2):
        for d in range(4):
            shell = sum((incoming(w) for w in layer(v, d)), Q(0))
            assert shell == incoming(v)
            assert (q-1)*(harmonic(v)-mean(harmonic, v, d)) == (1-Q(1, q**d))*incoming(v)
            Mn = mean(input_value, v, d)
            Mn1 = mean(input_value, v, d+1)
            raw = sum((input_value(w[:-1])-input_value(w) for w in layer(v, d+1)), Q(0))
            assert Mn-Mn1 == raw/q**(d+1)
            count += 3
        for c in alphabet:
            child = v+(c,)
            edge = harmonic(v)-harmonic(child)
            assert q*edge == incoming(v)+(q-1)*(boundary(v)-boundary(child))
            nonzero += int(bool(edge))
            count += 1
    assert nonzero
    return count, nonzero


if __name__ == "__main__":
    values = [controls(q) for q in range(2, 8)]
    print(f"{sum(a for a, _ in values)} exact identities over widths 2–7, "
          f"{sum(b for _, b in values)} nonzero projected coordinates: PASS")
