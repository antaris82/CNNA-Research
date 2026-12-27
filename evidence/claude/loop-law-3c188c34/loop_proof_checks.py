"""Claude: checks for the proof of the matched-loop law (own model). Ranks modulo primes are lower bounds;
the character decomposition gives the upper bound; equality of both makes each listed case exact."""
import itertools, numpy as np, sympy as sp
PR=[1048573,1048571]
class Span:
    def __init__(s,p): s.p=p; s.R=[]; s.c=[]
    def add(s,v):
        v=v%s.p
        for r,c in zip(s.R,s.c):
            if v[c]: v=(v-v[c]*r)%s.p
        nz=np.flatnonzero(v)
        if not len(nz): return False
        c=nz[0]; s.R.append(v*pow(int(v[c]),-1,s.p)%s.p); s.c.append(c); return True
def loop(N,h):
    n=len(h);G=[]
    for k in range(N):
        g=range(n) if k<N-1 else h; S=np.eye(N*n,dtype=np.int64)
        for u in range(n):
            i,j=k*n+u,((k+1)%N)*n+g[u]; S[i,i]=S[j,j]=0; S[i,j]=S[j,i]=1
        G.append(np.eye(N*n,dtype=np.int64)-S)
    return G
br=lambda a,b,p:(a@b-b@a)%p
def dims(N,h):
    res=set()
    for p in PR:
        D=loop(N,h); gens=[br(a,b,p) for a,b in itertools.combinations(D,2)]; gens=[g for g in gens if g.any()]
        S=Span(p); B=[]; todo=list(gens)
        while todo:                      # closure under ad of the generators gives the generated Lie algebra
            m=todo.pop()
            if S.add(m.ravel()): B.append(m); todo+= [br(g,m,p) for g in gens]
        T=Span(p); q=[br(a,b,p) for a in gens for b in B]    # [L,L] is spanned by ad(gens) applied to L
        for m in q: T.add(m.ravel())
        res.add((len(B),len(T.R)))
    assert len(res)==1; return res.pop()
def chars(cyc): return {sp.Rational(k,n) for n in cyc for k in range(n)}
def law(N,cyc):
    so=lambda m:m*(m-1)//2 if m>2 else 0
    return sum(so(N-1) if r==0 else so(N) if r==sp.Rational(1,2) else (N*N-1 if r<sp.Rational(1,2) else 0) for r in chars(cyc))
def run(cases):
    for N,c in cases:
        h=[];o=0
        for n in c: h+=[o+(x+1)%n for x in range(n)]; o+=n
        L,d=dims(N,h); l=law(N,c); print('N',N,'cycles',c,'Lie',L,'derived',d,'law',l,'centre',L-d); assert d==l and L-d==(1 if N==3 else 0)
def sector(N):
    """symbolic: link vectors in the sector of character z"""
    z=sp.symbols('z'); E=sp.eye(N); V=[E[:,k]-E[:,k+1] for k in range(N-1)]+[E[:,N-1]-z*E[:,0]]
    return sp.factor(sp.Matrix.hstack(*V).det())
def bargmann(N,t):
    z=np.exp(2j*np.pi*t); E=np.eye(N,dtype=complex); V=[(E[k]-E[k+1])/2**.5 for k in range(N-1)]+[(E[N-1]-z*E[0])/2**.5]
    P=[np.outer(v,v.conj()) for v in V]; X=np.eye(N,dtype=complex)
    for q in P: X=X@q
    # lines recovered from neighbouring brackets alone: kernel test of plane intersection
    A=[P[k]@P[(k+1)%N]-P[(k+1)%N]@P[k] for k in range(N)]; ok=True
    for k in range(N):
        a,b=A[k-1],A[k]; pa,pb=-a@a,-b@b; pa/=np.linalg.eigvalsh(pa)[-1]; pb/=np.linalg.eigvalsh(pb)[-1]
        w,U=np.linalg.eigh(pa+pb); u=U[:,-1]; ok&=abs(w[-1]-2)<1e-9 and w[-2]<2-1e-6 and np.allclose(np.outer(u,u.conj()),P[k])
    return np.trace(X)*(-2)**N, z, ok
if __name__=='__main__':
    run([(3,(1,)),(3,(2,)),(3,(3,)),(3,(4,)),(3,(5,)),(3,(6,)),(3,(7,)),(4,(1,)),(4,(2,)),(4,(2,1)),(4,(3,)),(4,(4,)),(4,(5,)),(5,(1,)),(5,(2,)),(5,(3,)),(5,(4,)),(5,(5,)),(6,(2,)),(6,(3,)),(6,(4,)),(7,(2,)),(7,(3,)),(4,(2,2)),(4,(4,2)),(3,(3,3)),(3,(3,2,1))])
    for N in range(3,8): print('N',N,'det of link vectors',sector(N))
    for N in range(3,8):
        for t in (1/3,1/4,1/5,2/5,1/7): 
            b,z,ok=bargmann(N,t); assert ok and min(abs(b-z),abs(b-z.conjugate()))<1e-9
    print('loop invariant equals (-1/2)^N times the holonomy (or its conjugate) and the lines are recovered from the brackets: N=3..7, five phases')
