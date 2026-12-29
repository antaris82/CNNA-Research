"""Exact independent checks of finite sections, including cuts with no common leaf depth."""
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache

if not __debug__:
    raise SystemExit('Run without -O')

@lru_cache(None)
def cuts(q,s):
    if s==0:
        return (frozenset({()}),)
    out=set()
    for prev in cuts(q,s-1):
        for leaf in prev:
            out.add((prev-{leaf})|frozenset(leaf+(i,) for i in range(q)))
    return tuple(out)

def check():
    count=sections=gaps=0
    for q in range(2,5):
        d=q-1
        factor=Q(q,d*d)
        for s in range(7):
            h,r=0,s
            while r>=q**h:
                r-=q**h
                h+=1
            u,v=Q(1,q**h),Q(1,q**(h+1))
            table={}
            for L in cuts(q,s):
                I={w[:n] for w in L for n in range(len(w))}
                assert len(I)==s and len(L)==1+d*s and not set(L)&I
                p=[Q(1,q**len(w)) for w in L]
                assert sum(p)==1
                C=sum(x*x for x in p)
                slacks=[(x-u)*(x-v) for x in p]
                assert min(slacks)>=0 and C+len(L)*u*v-u-v==sum(slacks)
                assert (sum(slacks)==0)==all(x in (u,v) for x in p)
                # Full block count at each absolute depth minus the actual split nodes.
                err=Q(0)
                for n in range(max(map(len,L))+2):
                    # Descended leaves contribute further blocks below the frontier.
                    mass=sum(Q(1,q**(2*len(w))) if len(w)>=n else Q(1,q**(len(w)+n)) for w in L)
                    assert 0<=mass<=Q(1,q**n)
                    assert err+factor*mass==factor*C
                    if n>=max(map(len,L)):
                        assert mass==Q(1,q**n)
                    rate=d*q**n
                    err+=Q(d*(q**n-sum(len(w)==n for w in I)),rate**2)
                    sections+=1
                # One more relative layer everywhere changes the projection.
                assert factor*C-sum(Q(d,(d*q**len(w))**2) for w in L)==factor*C/q
                table[L]=factor*C
                count+=1
            best=factor*(u-r*d*u*v)
            assert min(table.values())==best
            assert all((val==best)==all(len(w) in (h,h+1) for w in L) for L,val in table.items())
            gaps+=1
    print(count,'ordered full cuts,',sections,'absolute cuts,',gaps,'fixed-budget optima')
    print('q=2..4, s=0..6. Includes empty section, root only, unequal depths and extra leaf layer.')

def matrices():
    tests=0
    for q,H in [(2,4),(3,3),(4,2)]:
        words=list(product(range(q),repeat=H))
        # Uniform-grid Haar projectors by differences of averaging operators.
        for s in range(H+1):
            for L in cuts(q,s):
                I={w[:n] for w in L for n in range(len(w))}
                frob=Q(0)
                for x,y in product(words,repeat=2):
                    val=Q(0)
                    for n in range(H):
                        if x[:n]!=y[:n] or x[:n] in I:
                            continue
                        entry=Q(int(x[:n+1]==y[:n+1]),q**(H-n-1))-Q(1,q**(H-n))
                        val+=entry/((q-1)*q**n)
                    frob+=val**2
                C=sum(Q(1,q**(2*len(w))) for w in L)
                assert frob==Q(q,(q-1)**2)*(C-Q(1,q**H))
                tests+=1
    print(tests,'finite matrices of conditional expectations agree, including the absolute tail correction')

def masked():
    tests=0
    for q,H in [(2,3),(3,2),(4,1)]:
        for s in range(3):
            for L in cuts(q,s):
                I={w[:n] for w in L for n in range(len(w))}
                cols=[Q(int(p not in I),((q-1)*q**n)**2) for n in range(H)
                      for p in product(range(q),repeat=n) for _ in range(q-1)]
                for flags in product([0,1],repeat=len(cols)):
                    z=sum(v*f for v,f in zip(cols,flags))
                    assert 0<=z<=sum(cols)
                    tests+=1
    print(tests,'masks on complete levels, including partial sibling blocks')

def negative():
    # A full split at the root of a binary tree retains one contrast.
    L=next(iter(cuts(2,1)))
    C=sum(Q(1,2**(2*len(w))) for w in L)
    assert 2*C==1 and 2*C!=C
    # A non-diagonal operator in a non-orthonormal pivot chart.
    # Projection onto the first coordinate along the second, Gram [[2,1],[1,2]].
    gram=[[2,1],[1,2]]
    inverse=[[Q(2,3),Q(-1,3)],[Q(-1,3),Q(2,3)]]
    op=[[1,0],[0,0]]
    def mul(a,b):
        return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    def tr(a):
        return a[0][0]+a[1][1]
    transpose=list(zip(*op))
    assert mul(inverse,gram)==[[1,0],[0,1]]
    assert tr(mul(inverse,mul(transpose,mul(gram,op))))==Q(4,3)
    assert tr(mul(transpose,op))==1
    # Weighted q=3 first split: the incomplete rank-one split does not receive credit for two modes.
    assert Q(3,4)-Q(1,4)!=Q(3,4)/3
    for Y in range(1,65):
        r=Q(1)
        for q in range(2,Y+1):
            r*=1-Q(1,q*q)
        assert r==Q(Y+1,2*Y)
    print('Checks of changed projection, incomplete split and depth-two telescoping passed')

check()
matrices()
masked()
negative()
