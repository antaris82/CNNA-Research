from fractions import Fraction
from itertools import combinations, product

sets = [set(c) for n in range(1, 6) for c in combinations(range(5), n)]
exchanges = 0
for a, b in product(sets, repeat=2):
    small_then_big = set(product(a, b))
    reversed_order = set(product(b, a))
    assert len(small_then_big & reversed_order) == len(a & b)**2
    assert (small_then_big <= reversed_order) == (a == b)
    exchanges += 1

gaps = 0
for m, n in combinations(range(2, 25), 2):
    a, b = Fraction(1, m), Fraction(1, n)
    mid = (a + b)/2
    assert max(abs(mid-a), abs(mid-b)) == (a-b)/2
    for v in (0, mid/2, mid, (mid+1)/2, 1):
        assert max(abs(v-a), abs(v-b)) >= (a-b)/2
        gaps += 1

checks = 0
for q, r in combinations(range(1, 9), 2):
    sample = {(r-1, 0): Fraction(1)}
    for scale in map(Fraction, (-2, -1, 0, 1, 2)):
        reverse = {w: scale*(w[0]-w[1]) for w in product(range(q), range(r))}
        basis = sample.keys() | reverse.keys()
        distance = sum((sample.get(w, 0)-reverse.get(w, 0))**2 for w in basis)
        assert distance == 1 + sum(c**2 for c in reverse.values())
        checks += 1

print(f"{exchanges} finite alphabet pairs; {gaps} exact scalar marginal comparisons; {checks} finite orthogonality controls.")
print("These check terminal-label combinatorics and arithmetic, not existence of a higher-rank graph or a state.")
