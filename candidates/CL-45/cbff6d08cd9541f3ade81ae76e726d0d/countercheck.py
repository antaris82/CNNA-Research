from collections import Counter
from itertools import combinations, permutations, product
from random import Random

def prefix(p, w):
    return w.startswith(p)

def schedule(src, dst):
    d = max(map(len, src + dst), default=0)
    ps = [w.ljust(d, "0")+"00" for w in src]
    pt = [w.ljust(d, "0")+"10" for w in dst]
    live = list(src)
    counts = Counter()

    def move(i, new):
        old = live[i]
        station = old if prefix(old, new) else new
        assert abs(len(old)-len(new)) == 1
        assert (prefix(old,new) or prefix(new,old))
        for j, w in enumerate(live):
            if j == i:
                continue
            disjoint = not prefix(w,station) and not prefix(station,w)
            deep = len(w) >= len(station)+2
            assert disjoint or deep, (i,j,station,w)
            counts["incomparable" if disjoint else "depth-only"] += 1
        live[i] = new
        counts["hops"] += 1

    def descend(i, end):
        assert prefix(live[i], end)
        for k in range(len(live[i])+1, len(end)+1):
            move(i,end[:k])

    for i, t in enumerate(ps):
        descend(i,t)

    for i, t in enumerate(pt):
        while not prefix(live[i],t):
            move(i,live[i][:-1])
        descend(i,t)

    for i, t in enumerate(dst):
        while live[i] != t:
            assert prefix(t,live[i])
            move(i,live[i][:-1])

    assert live == list(dst)
    assert counts["hops"] <= len(src)*4*(d+2)
    if src and len(set(map(len,src))) == len(set(map(len,dst))) == 1 and len(src[0]) <= len(dst[0]):
        assert counts["hops"] <= len(src)*(len(dst[0])-len(src[0])+4+2*(d+2))
    return counts

def words(n):
    return ["".join(w) for w in product("01", repeat=n)]

finite = [w for n in range(3) for w in words(n)]
antichains = []
for k in range(len(finite)+1):
    for xs in combinations(finite,k):
        if all(not prefix(x,y) and not prefix(y,x) for x,y in combinations(xs,2)):
            antichains.append(xs)
counts = Counter()
for src, dst in product(antichains, repeat=2):
    if len(src) == len(dst):
        for perm in permutations(dst):
            counts.update(schedule(src,perm))
            counts["packets"] += 1

rng = Random(45)
for n in range(3,7):
    for _ in range(12):
        src = words(n)
        dst = words(n)
        rng.shuffle(dst)
        counts.update(schedule(tuple(src),tuple("10"+w for w in dst)))
        counts["packets"] += 1

assert counts["depth-only"] > 0
for k,v in sorted(counts.items()):
    print(f"{k}: {v}")

