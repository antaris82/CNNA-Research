from fractions import Fraction as Q
from itertools import product

PARENT = {1:0,2:0,3:1,4:1,5:2,6:2}
V = range(7)

def path(x):
    out = set()
    while x:
        out.add(x)
        x = PARENT[x]
    return out

p = {x:path(x) for x in V}
edges = list(PARENT)
counts = [0,0,0]
for a,e in product(V,edges):
    v = PARENT[e]
    far = e
    sign = Q(1) if e in p[a] else Q(-1)
    chi = {x:Q(e in (p[a]^p[x])) for x in V}
    g = {(x,y):Q(len((p[a]^p[x]) & (p[a]^p[y]))) for x,y in product(V,repeat=2)}
    for B in [list(V), sorted({a,e,v}), sorted({a,e,v,3,6})]:
        u = {x:sign*(Q(x == v)-Q(x == far)) for x in B}
        assert all(sum(g[x,y]*u[y] for y in B)==chi[x] for x in V)
        assert sum(chi[x]*u[x] for x in B)==1
        counts[0] += 1
    for x,y,r in product(V,V,[Q(1,7),Q(1),Q(13,5)]):
        direct = sum((r if f == e else Q(1)) for f in p[x]^p[y])
        assert direct == Q(len(p[x]^p[y])) + (r-1)*(chi[x]-chi[y])**2
        counts[1] += 1
for a,b,c,d,e,r in product(V,V,V,V,edges,[Q(1,7),Q(1),Q(13,5)]):
    def dist(x,y):
        return Q(len(p[x]^p[y]))+(r-1)*Q(e in p[x]^p[y])
    s = sorted((dist(a,b)+dist(c,d),dist(a,c)+dist(b,d),dist(a,d)+dist(b,c)))
    assert s[1] == s[2]
    counts[2] += 1
print(f'edge_load_anchor_and_full_denominator={counts[0]}')
print(f'anchor_free_weighted_distance={counts[1]}')
print(f'weighted_quartets_including_repeated_vertices={counts[2]}')
