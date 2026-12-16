from fractions import Fraction as Q
from itertools import product
from math import prod

parent = {1: 0, 2: 0, 3: 1, 4: 1, 5: 2, 6: 2}
vertices = tuple(range(7))
edges = tuple(parent)


def ancestors(x):
    out = set()
    while x:
        out.add(x)
        x = parent[x]
    return out


path = {x: ancestors(x) for x in vertices}
sign_vectors = tuple(product((0, 1), repeat=len(edges)))
rates = (Q(0), Q(1, 5), Q(1, 2), Q(4, 5), Q(1))


def encoded(x, mask):
    return prod(-1 if bit and e in path[x] else 1 for e, bit in zip(edges, mask))


cases = 0
for c, x, y in product(rates, vertices, vertices):
    coeff = c ** len(path[x] ^ path[y])
    p, q = (1 + c) / 2, (1 - c) / 2
    probs = [prod(q if bit else p for bit in mask) for mask in sign_vectors]
    assert sum(probs) == 1 and all(w >= 0 for w in probs)
    sign_mix = sum(w * encoded(x, mask) * encoded(y, mask) for w, mask in zip(probs, sign_vectors))
    instrument_mix = prod(c + (1 - c) * int((e in path[x]) == (e in path[y])) for e in edges)
    assert sign_mix == instrument_mix == coeff
    if c == 0:
        assert coeff == int(x == y)
    cases += 1
print(f"two_channel_representations_and_complete_dephasing={cases}")

cases = 0
for c, d, x, y in product(rates, rates, vertices, vertices):
    power = len(path[x] ^ path[y])
    assert c**power * d**power == (c*d)**power
    cases += 1
print(f"finite_composition={cases}")

assert 3 in path[3] and 3 not in path[4]
assert (Q(1, 2) * encoded(3, (0, 0, 1, 0, 0, 0))**2,
        Q(1, 2) * encoded(4, (0, 0, 1, 0, 0, 0))**2) == (Q(1, 2), Q(1, 2))
print("opposite_cut_records_equal_sign_probabilities=1")
