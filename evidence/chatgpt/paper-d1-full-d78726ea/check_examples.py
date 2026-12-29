"""Independent finite regression tests for D1. Python >= 3.10, exact arithmetic throughout."""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import cache
from math import prod, isqrt

if not __debug__:
    raise SystemExit('Run without -O')
def dot(a,b):
    return sum((x*y for x,y in zip(a,b,strict=True)),Q(0))
def mv(A,x):
    return [dot(row,x) for row in A]
def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]
def inverse(A):
    n = len(A)
    M = [list(map(Q,x)) + e for x,e in zip(A,eye(n))]
    for j in range(n):
        k = next(k for k in range(j,n) if M[k][j])
        M[k], M[j] = M[j], M[k]
        M[j] = [x/M[j][j] for x in M[j]]
        for k in range(n):
            if k != j:
                M[k] = [x-M[k][j]*y for x,y in zip(M[k],M[j])]
    assert [r[:n] for r in M] == eye(n)
    return [r[n:] for r in M]
def reduced(A):
    return [r[1:] for r in A[1:]]
def perturb(A,p,t):
    return [[z+t*p[i]*p[j] for j,z in enumerate(row)] for i,row in enumerate(A)]
def schur(n,edges,b,z=Q(0)):
    # Assemble the Laplacian from individual edges, then eliminate the last n-b vertices.
    L = [[z*int(i==j) for i in range(n)] for j in range(n)]
    for i,j,r in edges:
        c = Q(1,r)
        L[i][i] += c
        L[j][j] += c
        L[i][j] -= c
        L[j][i] -= c
    while len(L)>b:
        last = L[-1]
        assert last[-1] > 0
        L = [[v-row[-1]*last[j]/last[-1] for j,v in enumerate(row[:-1])] for row in L[:-1]]
    return L

def tripods():
    samples = [((1,4,4),[5,5,8],[[5,1],[1,5]],[(0,1,-1),(2,-1,-1)]),
               ((2,2,5),[4,7,7],[[4,2],[2,7]],[(1,1,-2),(1,-1,0)])]
    checks = 0
    for arms,dist,G,vectors in samples:
        edges = []
        n = 4
        for i,k in enumerate(arms):
            path = [3,*range(n,n+k-1),i]
            n += k-1
            edges.extend((a,b,1) for a,b in zip(path,path[1:]))
        L = schur(n,edges,3)
        assert mv(L,[1]*3)==[0]*3
        assert sorted(x+y for x,y in combinations(arms,2)) == dist
        K = reduced(L)
        assert inverse(K)==G
        for v,r in zip(vectors,(Q(1,4),Q(1,2))):
            assert mv(L,v)==[r*x for x in v]
        D = max(G[i][i] for i in range(2))
        eps = Q(1,8*D*(2*D+1))
        for a,b,c in product((-eps,eps),repeat=3):
            M = [[K[0][0]+a,K[0][1]+b],[K[1][0]+b,K[1][1]+c]]
            assert all(abs(t-u)<Q(1,2) for row,g in zip(inverse(M),G) for t,u in zip(row,g))
        for j in range(len(edges)+1):
            # One additional leaf outside the marked hull, including a change on the leaf edge.
            chi = [1,1] if j<arms[0] else [1,0] if j<sum(arms[:2]) else [0,1] if j<len(edges) else [0,0]
            u = mv(K,chi)
            h = dot(u,chi)
            assert 0<=h<=1
            for r in [Q(1,5),Q(1),Q(7,3),Q(10)]:
                E = edges+[(3,n,1)]
                E[j] = (*E[j][:2],r)
                measured = reduced(schur(n+1,E,3))
                assert inverse(measured)==perturb(G,chi,r-1)
                assert measured==perturb(K,u,-(r-1)/(1+(r-1)*h))
                checks += 1
    print('Unit-edge tripods 2, extremal symmetric noise matrices 16, edge perturbations',checks)

def network():
    K = reduced(schur(4,[(i,j,Q(1024,w)) for i,j,w in
                [(0,1,9),(0,2,2),(0,3,2),(1,2,8),(1,3,8)]],4))
    G = inverse(K)
    assert G==[[Q(512,305)*x for x in r] for r in [[50,40,40],[40,93,32],[40,32,93]]]
    S = [G[i][i]+G[j][j]+G[k][k]-2*G[j][k] for i,j,k in [(0,1,2),(1,0,2),(2,0,1)]]
    assert (S[0]-S[1])/4==Q(2048,305) and S[1]==S[2]
    edges = [(0,2,1),(1,2,1)]
    for z in [Q(0),Q(1,10),Q(1),Q(3)]:
        A = schur(3,edges,2,z)
        B = schur(4,edges+[(2,3,1)],2,z)
        v = 1/(2+z)-1/(2+z+z/(1+z))
        assert perturb(A,[1,1],v)==B
        assert (v==0)==(z==0)
        if z==1:
            assert 2*v==Q(2,21)
    print('Quartet approximation lower bound', (S[0]-S[1])/4, 'and pendant tests 4')

def level(q,n,values):
    # Work directly with averages on depth-n leaves, storing words in travel order.
    size = q**n
    avg = {a:values[a] for a in values}
    E = Q(0)
    for k in reversed(range(n)):
        for p in product(range(q),repeat=k):
            child = [avg[p+(j,)] for j in range(q)]
            avg[p] = sum(child,Q(0))/q
            E += Q(q-1,q)*sum((x-avg[p])**2 for x in child)
    jump = Q(0)
    for a,b in combinations(values,2):
        k = next(i for i in range(n) if a[i]!=b[i])
        jump += Q(q-1,q+1)*(q**(2*k+1)+1)*(values[a]-values[b])**2
    assert jump/size**2==E
    return avg[()],E
def capacity():
    checks = 0
    for q,n in [(2,1),(2,5),(3,3),(4,3),(5,2)]:
        W = list(product(range(q),repeat=n))
        h = {a:sum((Q(1) if a[k]==0 else -Q(1,q-1)) for k in range(n) if not any(a[:k]))/n for a in W}
        assert level(q,n,h)==(0,Q(1,n)) and h[W[0]]==1
        assert sum(v*v for v in h.values())/len(W) <= Q(1,n)
        for a in W[1:]:
            g = {w:Q(w==a)-Q(1,len(W)) for w in W}
            _,E = level(q,n,g)
            _,S = level(q,n,{w:g[w]+h[w] for w in W})
            assert S-E-Q(1,n)==2*g[W[0]]/n
            checks += 1
    print('Jump form and point-evaluation polarization on centered leaf vectors',checks)

@cache
def trees(q,s):
    if s==0:
        return (Q(1),)
    values=[]
    for sizes in product(range(s),repeat=q):
        if sum(sizes)==s-1:
            for c in product(*(trees(q,t) for t in sizes)):
                values.append(sum(c,Q(0))/(q*q))
    return tuple(values)
def budget():
    total = 0
    for q in range(2,5):
        h = 0
        for s in range(7):
            if (q**(h+1)-1)//(q-1)<=s:
                h += 1
            r = s-(q**h-1)//(q-1)
            costs = trees(q,s)
            assert min(costs)==Q(1,q**h)-Q(r*(q-1),q**(2*h+1))
            total += len(costs)
    assert min(trees(2,5))==Q(3,16) and max(trees(2,5))==Q(171,512)
    print('All ordered full trees for q=2..4 and s=0..6',total)

def modes():
    for q in range(2,10):
        R = tau = moment = partial = Q(0)
        for n in range(15):
            assert R==Q(1,q-1)*(1-Q(1,q**n))
            R = (1+R)/q
            assert 0<=1/R-q+1<=Q(1,q**n)
            tau += Q(1,q**n)
            assert Q(q-1,q)*tau==1-Q(1,q**(n+1))
            assert Q(q-1,q)*tau==(q-1)*R
            moment += Q(q-1,q+1)*(q**(2*n+1)+1)*Q(q-1,q**(2*n+1))
            assert moment==Q((n+1)*(q-1)**2,q+1)+Q(q*(q-1),(q+1)**2)*(1-Q(1,q**(2*n+2)))
            partial += Q(1,(q+n+1)**2)
            if (q,n)==(2,1):
                assert partial==Q(25,144)
            for w in [Q(0),Q(1,q*q),Q(1,q),Q(2,q)]:
                Z = sum((q-1)*q**k*w**k for k in range(n+1))
                if q*w>=1:
                    assert Z>=(q-1)*(n+1)
                else:
                    assert (1-q*w)*Z/(q-1)==1-(q*w)**(n+1)
                if w==Q(1,q*q):
                    assert Z/q==Q(q-1,q)*tau
        # The integral comparison gives a rational interval for the infinite shell sum.
        for n in range(15):
            P = sum((Q(1,(q+i+1)**2) for i in range(n)),Q(0))
            assert P+Q(1,2*(q+n))<=partial+Q(1,q+16)<=partial+Q(1,q+15)<=P+Q(1,q+n)
    print('Wired response, trace, normalization, critical moments and shell enclosures 120 levels')

def frame():
    cases = 0
    for q in range(2,7):
        d = Q(q-1,q)
        V = [[Q(1) if i==j else -Q(1,q-1) for i in range(q)] for j in range(q)]
        for f in product((-1,0,1), repeat=q):
            x = mv(V,f)
            read = [d*dot(v,x) for v in V]
            assert x==[d*y for y in mv(V,read)]
            assert d*dot(x,x)==d*dot(read,read)
            assert sum(bool(t) for t in read)!=1
            for m in range(1,q+1):
                y = mv(V,list(f[:m])+[0]*(q-m))
                u = mv(V,[1]*m+[0]*(q-m))
                terms = [d*d*dot(v,y) if i<m else Q(0) for i,v in enumerate(V)]
                S = mv(V,terms)
                assert [q*(a-b) for a,b in zip(y,S)]==[sum(f[:m])*t for t in u]
            cases += 1
    print('Sibling frames, partial lists and singleton exclusion',cases,'integer inputs')
def angles():
    count = 0
    for q in range(2,7):
        for r in range(q+1,q+5):
            answers=[]
            for k in range(1,6):
                a = Q(r-q,(q+1)*(r-1))
                lam = a*(1-Q(1,q**(2*k)))
                answers.append(lam)
                tau = sum(Q(1,q**n) for n in range(2*k))
                assert lam/a==Q(q-1,q)*tau
                c = 2*lam-1
                t = 1-c*c
                beta = 4*c*c-2
                assert t>0
                if (q,r,k)==(2,3,1):
                    assert (lam,c,t,beta)==(Q(1,8),-Q(3,4),Q(7,16),Q(1,4))
                # Represent y=s*b, so all arithmetic is rational even for irrational sine.
                for x0,b0 in [(0,1),(1,0),(2,-3),(-1,4)]:
                    for sign in (-1,1):
                        x,b = Q(x0),Q(b0)
                        T = (x*x+t*b*b)/2
                        out=[]
                        for _ in range(3):
                            out.append((x*x/2,t*b*b/2))
                            assert sum(out[-1])==T
                            x,b = c*x-sign*t*b,sign*x+c*b
                        for z0,z1,z2 in zip(*out):
                            assert 2*(z0-beta*z1+z2)/(2-beta)==T
                            count += 1
            assert answers[1]/answers[0]-1==Q(1,q*q)
    for x,y in product(map(Q,range(-3,4)),repeat=2):
        a,b = (x+y)/2,(x-y)/2
        assert ((a+b)**2/2,(a-b)**2/2)==(x*x/2,y*y/2)
    print('Three-sample identities over both orientations and arms', count)

def sieve():
    cases = 0
    for Y in range(1,11):
        for mask in range(1<<(Y-1)):
            S = [p for p in range(2,Y+1) if mask & (1<<(p-2))]
            rho = prod((Q(p-1,p) for p in S),start=Q(1))
            for n in range(11):
                H = prod((sum((Q(1,p**i) for i in range(n)),Q(0)) for p in S),start=Q(1))
                assert rho*H==prod(1-Q(1,p**n) for p in S)
                if n>=2:
                    assert 0<=1-rho*H<=Q(Y-1,Y*2**(n-1))
                cases += 1
    prime = lambda p:p>1 and all(p%d for d in range(2,isqrt(p)+1))
    @cache
    def Phi(x,y):
        return sum(all(i%p for p in range(2,y+1) if prime(p)) for i in range(1,int(x)+1))
    @cache
    def R(x,y):
        if y<=1:
            return int(x)-x
        if not prime(y):
            return R(x,y-1)
        return R(x,y-1)-R(x/y,y-1)
    intervals = 0
    for y in range(14):
        S = [p for p in range(2,y+1) if prime(p)]
        rho = prod((Q(p-1,p) for p in S), start=Q(1))
        Y = max(1,y)
        for X in [Q(i) for i in range(104)]+[Q(1,3),Q(11,2),Q(80,7),Q(311,3)]:
            P = Phi(X,y)
            assert R(X,y)==P-X*rho
            for n in range(2,12):
                H = prod((sum(Q(1,p**k) for k in range(n)) for p in S), start=Q(1))
                b = Q(Y-1,Y*2**(n-1))
                Rn = P-X/H
                assert Rn<=R(X,y)<=Rn+X*rho*b/(1-b)
                if y==5 and X==101:
                    assert (Rn>0)==(n>=9)
                    if n==2:
                        assert Rn==-Q(181,12)
                intervals += 1
    assert (R(Q(100),5),R(Q(101),5))==(-Q(2,3),Q(1,15))
    for X in range(2,150):
        pi = lambda y:sum(map(prime,range(1,y+1)))
        y = isqrt(X)
        assert pi(X)==Phi(Q(X),y)+pi(y)-1
    print('Width subsets with cutoffs and depths',cases,'interval enclosures',intervals)
    print('X=101, y=5. R2=-181/12, R=1/15, first positive truncation N=9')
def ancestor_cut():
    # Build conductances directly from all starting words. Only strict descendants contribute.
    vertices = [(), (0,), (0,0), (0,1), (1,), (1,0), (1,1)]
    pairs = [(i,j) for i,u in enumerate(vertices) for j,v in enumerate(vertices)
             if len(u)<len(v) and v[:len(u)]==u]
    def layer_weights(H):
        C = {edge:Q(0) for edge in pairs}
        for L in range(1,H+1):
            for start in product(range(2),repeat=L):
                marked = [i for i,v in enumerate(vertices) if len(v)<L and start[:len(v)]==v]
                for i,j in combinations(marked,2):
                    a,b = sorted((i,j),key=lambda k:len(vertices[k]))
                    m = L-1-len(vertices[a])
                    n = L-1-len(vertices[b])
                    C[a,b] += Q(1,8*2**m*2**n)**2
        return C
    def sums(C):
        # Eliminate the other branch explicitly, then inject currents on B,C,D.
        L = schur(7,[(i,j,1/c) for (i,j),c in C.items() if c],4)
        G = inverse(reduced(L))
        return tuple(sum(G[i][i] for i in range(3))-2*G[j][k]
                     for j,k in ((1,2),(0,2),(0,1)))
    for H in range(2,10):
        C = layer_weights(H)
        for (i,j),c in C.items():
            n = len(vertices[j])
            g = n-len(vertices[i])
            assert c==Q(1,2**(5+2*g))*sum(Q(1,8**k) for k in range(H-n))
        if H==3:
            assert [1024*C[p] for p in [(0,1),(0,2),(0,3),(1,2),(1,3)]]==[9,2,2,8,8]
            S = sums(C)
            assert S==(Q(88064,305),Q(79872,305),Q(79872,305))
            assert (S[0]-S[1])/4==Q(2048,305)
    # Complete the geometric series on the same seven vertices using the next layer.
    D = layer_weights(10)
    infinite = {e:C[e]+Q(8,7)*(D[e]-C[e]) for e in C}
    assert [1024*infinite[p] for p in [(0,1),(0,2),(1,2)]]==[Q(64,7),Q(16,7),Q(64,7)]
    S = sums(infinite)
    assert S==(Q(1296,5),Q(1168,5),Q(1168,5))
    assert (S[0]-S[1])/4==Q(32,5)
    print('Seven-vertex ancestor network. All binary starts at cuts 2..9, bounds 2048/305 and 32/5')

@cache
def internal_nodes(q,s):
    if s==0:
        return ((),)
    result=[]
    for sizes in product(range(s),repeat=q):
        if sum(sizes)==s-1:
            for kids in product(*(internal_nodes(q,t) for t in sizes)):
                result.append(((),)+tuple((j,)+w for j,sub in enumerate(kids) for w in sub))
    return tuple(result)

def hs_blocks():
    total=0
    for q in range(2,5):
        for s in range(7):
            base = Q(q,(q-1)**2)
            for nodes in internal_nodes(q,s):
                I=set(nodes)
                assert len(I)==s
                leaves = ({()}|{u+(j,) for u in I for j in range(q)})-I
                assert len(leaves)==1+(q-1)*s
                C = sum(Q(1,q**(2*len(w))) for w in leaves)
                # Independent check via the total trace minus the eigenmodes actually kept.
                lost = base-sum(Q(q-1,((q-1)*q**len(w))**2) for w in I)
                assert lost==base*C
                also_leaves = lost-sum(Q(q-1,((q-1)*q**len(w))**2) for w in leaves)
                assert also_leaves==lost/q
                total += 1
    print('Squared Hilbert-Schmidt errors from retained blocks and one extra layer',total,'trees')
    # Matrix test without a spectral tail formula: subtract conditional expectations on a uniform grid.
    count = 0
    for q,H in [(2,4),(3,3),(4,2)]:
        W=list(product(range(q),repeat=H))
        for s in range(H+1):
            for nodes in internal_nodes(q,s):
                I=set(nodes)
                leaves=({()}|{u+(j,) for u in I for j in range(q)})-I
                # For a pair of leaves, testing whether the shared parent was split
                # directly selects the omitted differences of conditional expectations.
                frob=Q(0)
                for x,y in product(W,repeat=2):
                    entry=Q(0)
                    for n in range(H):
                        if x[:n]==y[:n] and x[:n] not in I:
                            entry+=Q(q*int(x[n]==y[n])-1,q**(H-n))/((q-1)*q**n)
                    frob+=entry*entry
                assert frob==Q(q,(q-1)**2)*(sum(Q(1,q**(2*len(w))) for w in leaves)-Q(1,q**H))
                count+=1
    assert (Q(3,8),Q(171,256))==(2*min(trees(2,5)),2*max(trees(2,5)))
    print('Direct finite matrices of conditional expectations',count)

for check in (tripods,network,ancestor_cut,capacity,budget,hs_blocks,modes,frame,angles,sieve):
    check()
print('All finite controls passed')
