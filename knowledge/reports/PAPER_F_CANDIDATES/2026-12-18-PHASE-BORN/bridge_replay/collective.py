"""Exact control for the CL-135 collective identity using individual reads."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

trials = falling = rising = constant = 0
for p in range(2, 6):
    g = Q(p - 1, p**3)
    a = 1 - 8*g*(1 - g)
    for partial in product(range(-2, 3), repeat=p-1):
        block = partial + (-sum(partial),)
        for j, source in enumerate(block):
            neighbors = block[:j] + block[j+1:]
            total = sum(x*x for x in neighbors)
            remaining = Q(source)
            other = tuple(map(Q, neighbors))
            last = total
            for n in range(1, 13):
                sent = remaining * (1-a)
                remaining *= a
                other = tuple(x + sent/(p-1) for x in other)
                assert sum(other) + remaining == 0
                now = sum(x*x for x in other)
                assert (p-1)*(total - now) == source**2 - remaining**2
                assert (now < last) == (source != 0)
                assert (now == last) == (source == 0)
                assert Q(p-1,p)*(now + remaining**2) + source**2 - remaining**2 == Q(p-1,p)*(total + source**2)
                trials += 1
                falling += int(now < last)
                constant += int(now == last)
                rising += int(any(y*y > x*x for x,y in zip(neighbors,other)))
                last = now

assert falling and constant and 0 < rising < falling
print("checked transitions",trials)
print("aggregate strictly decreases",falling)
print("aggregate unchanged for dark selected port",constant)
print("some neighbor exceeds its initial square",rising)
