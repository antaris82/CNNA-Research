from collections import Counter
from fractions import Fraction
from itertools import permutations
from random import Random

nodes = ("", "0", "1", "00", "01", "10", "11", "011")

def common_len(u, v):
    for k, (a, b) in enumerate(zip(u, v)):
        if a != b:
            return k
    return min(len(u), len(v))

def dist(u, v):
    return len(u) + len(v) - 2*common_len(u, v)

def greedy(source, demand):
    p, q = source.copy(), demand.copy()
    result = []
    while p:
        u, v = max(((u,v) for u in p for v in q), key=lambda uv: common_len(*uv))
        w = min(p[u], q[v])
        result.append((u,v,w))
        p[u] -= w
        q[v] -= w
        if not p[u]:
            del p[u]
        if not q[v]:
            del q[v]
    assert not q
    return result

rng = Random(68)
checks = 0
for units in range(1,7):
    for _ in range(20):
        ss = rng.choices(nodes,k=units)
        tt = rng.choices(nodes,k=units)
        p = {u:Fraction(w,units) for u,w in Counter(ss).items()}
        q = {v:Fraction(w,units) for v,w in Counter(tt).items()}
        plan = greedy(p,q)
        src, dst = Counter(), Counter()
        for u,v,w in plan:
            assert w > 0
            src[u] += w
            dst[v] += w
        assert src == p and dst == q
        for e in nodes:
            crossing = sum(w for u,v,w in plan if u.startswith(e) != v.startswith(e))
            imbalance = abs(sum(w for u,w in p.items() if u.startswith(e)) -
                            sum(w for v,w in q.items() if v.startswith(e)))
            assert crossing == imbalance
        cost = sum(w*dist(u,v) for u,v,w in plan)
        brute = Fraction(min(sum(dist(u,v) for u,v in zip(ss, permutation))
                             for permutation in permutations(tt)),units)
        assert cost == brute
        checks += 1
print(f"{checks} exact rational cases; marginals, every cut, and brute-force permutation optima agree")

