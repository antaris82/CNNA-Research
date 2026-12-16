from collections import Counter
from itertools import combinations_with_replacement, product
from math import prod

def tail_word(letter, height):
    root, q = letter
    return {(root + suffix, q) for suffix in product(range(q), repeat=height - len(root))}

def check_word(word, height):
    tail = set()
    for a in word:
        tail.symmetric_difference_update(tail_word(a, height))
    counts = Counter(q for _, q in word)
    roots = {v for v, _ in tail}
    live = {(v, q) for v in roots for q in range(2, 5)
            if sum((v, t) in tail for t in range(q, 5)) % 2}
    assert bool(tail) == bool(live)
    if tail:
        return False
    for q, n in counts.items():
        assert (n % 2) == 0 or q % 2 == 0
    rank = sum(q ** (height - len(v)) - 1 for v, q in word)
    assert rank % 2 == len(word) % 2
    return True

cuts = tuple(product(((), (0,), (1,), (2,)), (2, 3, 4)))
counts = [0, 0]
for m in range(8):
    for word in combinations_with_replacement(cuts, m):
        counts[0] += 1
        counts[1] += check_word(word, 3)

for q in range(2, 5):
    shell = (((), q),) + tuple(((c,), q) for c in range(q))
    assert check_word(shell, 3)
    print(f"arity {q}: {len(shell)} letters, root-shell rank {q-1}, "
          f"normalized signs cancel; parity={(q-1)%2}")
base = (((), 2), ((0,), 2), ((1,), 2))
triple = (((), 3), ((0,), 3), ((1,), 3), ((2,), 3))
assert check_word(base + triple, 3)
assert check_word(base + base + triple, 3)
print(f"{counts[0]} exact multiset checks, {counts[1]} with all tail signs trivial")
print("Counts validate only the finite combinatorial model, not the carrier proof.")
