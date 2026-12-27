"""Reconcile all perfect matchings with only three labeled sets. Integer and rational tests."""
from itertools import permutations, product, combinations
from collections import Counter
import sympy as sp

S=list(permutations(range(3)))
unit=S[0]
def after(p,q):
    return tuple(p[t] for t in q)
def inv(p):
    return tuple(p.index(u) for u in range(len(p)))
def swap(a,b,g):
    s=list(range(9))
    for u,v in enumerate(g):
        i,j=3*a+u,3*b+v
        s[i],s[j]=j,i
    return tuple(s)
def group(gs):
    U={tuple(range(9))}
    while True:
        V=U|{after(s,t) for s in gs for t in U}
        if U==V:return U
        U=V
def word(a,b,c):
    T=after(c,after(a,after(b,a)))
    return after(T,after(a,after(T,a)))
def cycles(p):
    unseen=set(range(len(p)))
    out=[]
    while unseen:
        v=unseen.pop()
        n=1
        while p[v] in unseen:
            v=p[v]
            unseen.remove(v)
            n+=1
        out.append(n)
    return tuple(sorted(out))
I=sp.eye(9)
Z=sp.zeros(9)
def M(g):
    return I[:,list(g)]
def basis(xs):
    if not xs: return []
    p=sp.Matrix.hstack(*(x.vec() for x in xs)).rref()[1]
    return [xs[j] for j in p]
def brackets(xs):
    return basis([a*b-b*a for a,b in combinations(xs,2)])
def closure(t):
    xs=brackets(t)
    while True:
        ys=basis(xs+brackets(xs))
        if len(ys)==len(xs):return ys
        xs=ys
def audit(h):
    s=[swap(0,1,unit),swap(1,2,unit),swap(2,0,h)]
    R=[M(g) for g in s]
    W=closure([(I-r)/2 for r in R])
    D=brackets(W)
    if cycles(h)==(1,2):
        tau=M(tuple(3*a+h[j] for a in range(3) for j in range(3)))
        Q=(I-tau)/2
        assert Q*Q==Q and Q.rank()==3 and len(D)==3
        assert all(x==Q*x*Q and x.T==-x for x in D)
    if cycles(h)==(3,):
        C=M(word(*s))
        assert C**3==I and all(C*r==r*C for r in R)
        J=C-C.T
        Q=-J*J/3
        assert Q*Q==Q and Q.rank()==6 and len(D)==8
        assert all(x==Q*x*Q and x.T==-x and x*J==J*x and sp.trace(J*x)==0 for x in D)
        # Intertwiner equations on W. Columns of U span separately balanced contrasts.
        U=sp.Matrix.hstack(*Q.columnspace())
        V=(U.T*U).inv()*U.T
        T=[V*r*U for r in R]
        assert all(U*t==r*U for r,t in zip(R,T))
        E=sp.eye(6)
        H=sp.Matrix.vstack(*(sp.kronecker_product(E,t)-sp.kronecker_product(t.T,E) for t in T))
        assert H.rank()==34 and H*E.vec()==sp.zeros(108,1)
        assert H*(V*J*U).vec()==sp.zeros(108,1)
        assert sp.Matrix.hstack(E.vec(),(V*J*U).vec()).rank()==2
    return len(W),len(D)
ranks={p:audit(p) for p in S}
counts=Counter()
for i,j,k in product(S,repeat=3):
    s=[swap(0,1,i),swap(1,2,j),swap(2,0,k)]
    h=after(k,after(j,i))
    # Local relabelling from aligned coordinates to the original ones.
    G=tuple(3*a+u for a,p in enumerate((unit,i,after(j,i))) for u in p)
    assert [after(inv(G),after(r,G)) for r in s]==[swap(0,1,unit),swap(1,2,unit),swap(2,0,h)]
    H=group(s)
    orbits={tuple(sorted({t[x] for t in H})) for x in range(9)}
    assert sorted(map(len,orbits))==[3*n for n in cycles(h)]
    centre=[t for t in H if all(after(t,r)==after(r,t) for r in s)]
    if len(orbits)==1:
        z=word(*s)
        assert sorted([tuple(range(9)),z,after(z,z)])==sorted(centre)
        assert cycles(z)==(3,3,3)
    counts[(cycles(h),len(orbits),len(H),len(centre),*ranks[h])]+=1
print('cycle type, components, group, center, skew Lie rank, derived rank, cases')
for info,total in sorted(counts.items()):
    print(*info,total)
assert sum(counts.values())==216
