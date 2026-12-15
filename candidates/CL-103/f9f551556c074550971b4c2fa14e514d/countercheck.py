from fractions import Fraction as Q
from itertools import combinations, product

def dot(a, b):
    return sum((x*y for x,y in zip(a,b)), Q(0))

def normed(xs, n):
    return [x/n for x in xs]

def linear(vs, cs, p):
    return [sum((c*v[j] for c,v in zip(cs,vs)), Q(0)) for j in range(p)]

tested = dict(frame_vectors=0, partitions=0, spectral_vectors=0, finite_traces=0)
for p in range(2, 10):
    c = Q(p-1,p)
    v = [[Q(1) if i==j else -Q(1,p-1) for j in range(p)] for i in range(p)]
    amb = list(range(p))
    U = [tuple(Q(int(j==i)-int(j==p-1)) for j in amb) for i in range(p-1)]
    def cut(I, x):
        return linear([v[i] for i in I], [c*x[i] for i in I], p)
    assert linear(v, [Q(1)]*p, p) == [0]*p
    for a in product(range(-1,2), repeat=p-1):
        x = tuple(map(Q,a))+(-Q(sum(a)),)
        assert all(c*dot(x,vj)==x[j] for j,vj in enumerate(v))
        assert cut(amb, x)==list(x) and cut([],x)==[0]*p
        assert sum(c*t*t for t in x)==c*dot(x,x)
        tested["frame_vectors"] += 1
    for d in range(p+1):
        for K in combinations(amb,d):
            L=tuple(i for i in amb if i not in K)
            r=len(L)
            for x in U:
                assert cut(K,x)==[a-b for a,b in zip(x,cut(L,x))]
            tr=sum(c*c*dot(vj,vj) for vj in (v[j] for j in K))
            assert tr==Q(d*(p-1),p)
            tested["finite_traces"]+=1
            if 0<d<p:
                w=linear([v[i] for i in L],[Q(1)]*r,p)
                assert c*dot(w,w)==Q(r*d,p-1)
                assert cut(K,w)==[Q(r,p)*a for a in w]
                assert w==[-t for t in linear([v[j] for j in K],[Q(1)]*d,p)]
                for j in K[1:]:
                    contrast=[a-b for a,b in zip(v[j],v[K[0]])]
                    assert cut(K,contrast)==contrast
                    tested["spectral_vectors"]+=1
                tested["spectral_vectors"]+=1
                pi=normed([t*t for t in w],dot(w,w))
                assert all(pi[j]==(Q(r,p*d) if j in K else Q(d,p*r)) for j in amb)
                assert sum(pi[j] for j in K)==Q(r,p)
                if d==1:
                    assert pi[K[0]]==1-Q(1,p) and sum(pi[j] for j in L)==Q(1,p)
                    assert (pi[K[0]]>Q(1,2)) == (p>=3)
                else:
                    assert max(pi[j] for j in K)<Q(1,d)
            tested["partitions"]+=1
print(tested, "PASS")
