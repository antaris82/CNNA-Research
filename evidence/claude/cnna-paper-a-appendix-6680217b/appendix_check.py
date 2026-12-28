# Claude, independent exact check of Appendix A (Paper A, 6680217b). Standard library only.
# Method: everything from pairwise tree distances (Green block by the three-point formula and its
# inverse); no potential equation is solved on the tree. The paper's script was read, not run.
from fractions import Fraction as F
import random
def inv(M):
    n=len(M); A=[list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        k=next(r for r in range(c,n) if A[r][c]); A[c],A[k]=A[k],A[c]
        p=A[c][c]; A[c]=[x/p for x in A[c]]
        for r in range(n):
            if r!=c and A[r][c]:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [r[n:] for r in A]
def dist(n,edges):
    D=[[0 if i==j else 10**9 for j in range(n)] for i in range(n)]
    for x,y in edges: D[x][y]=D[y][x]=1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                D[i][j]=min(D[i][j],D[i][k]+D[k][j])
    return D
def green(D,a,X): return [[F(D[a][x]+D[a][y]-D[x][y],2) for y in X] for x in X]
def solve(D,g):
    """energy and evaluation x -> u(x) of the free minimiser with values g"""
    T=sorted(g); a=T[0]; X=T[1:]
    if not X: return F(0),(lambda x:F(g[a]))
    L=inv(green(D,a,X)); h=[F(g[x])-g[a] for x in X]
    c=[sum(L[i][j]*h[j] for j in range(len(X))) for i in range(len(X))]
    E=sum(p*q for p,q in zip(h,c))
    return E,(lambda x:g[a]+sum(F(D[a][x]+D[a][y]-D[x][y],2)*cy for y,cy in zip(X,c)))
def hull(D,T,n): a=min(T); return {z for z in range(n) if any(D[a][z]+D[z][b]==D[a][b] for b in T)}
def R(D,T,p): return F(0) if p in T else 1/solve(D,{**{t:F(0) for t in T},p:F(1)})[0]
def case(D,n,g,A,B):
    HA,HB=hull(D,A,n),hull(D,B,n); assert not HA&HB
    d,p,q=min((D[p][q],p,q) for p in HA for q in HB)
    EA,uA=solve(D,{t:g[t] for t in A}); EB,uB=solve(D,{t:g[t] for t in B}); E,_=solve(D,g)
    assert E==EA+EB+(uA(p)-uB(q))**2/(R(D,A,p)+d+R(D,B,q)); same=uA(p)==uB(q)
    assert (E==EA+EB)==same
    return same
if __name__=='__main__':
    # same seed and same order of random draws as the paper, so that its count can be compared
    r=random.Random(20261228); same=0
    for _ in range(256):
        n=r.randrange(5,15); edges=[(r.randrange(v),v) for v in range(1,n)]
        l,rt=r.choice(edges); D=dist(n,edges)
        br=sorted(z for z in range(n) if D[z][rt]<D[z][l]); si=[sorted(set(range(n))-set(br)),br]
        AB=[]
        for s in si:
            k=r.randrange(1,min(4,len(s))+1); AB.append(set(r.sample(s,k)))
        g={x:F(r.randrange(-7,8),r.randrange(1,5)) for x in AB[0]|AB[1]}
        same+=case(D,n,g,*AB)
    print('paper sample: 256 trees, equal gates',same)
    r=random.Random(4711); s2=0
    for _ in range(400):
        n=r.randrange(2,13); edges=[(r.randrange(v),v) for v in range(1,n)]; l,rt=r.choice(edges); D=dist(n,edges)
        B=[z for z in range(n) if D[z][rt]<D[z][l]]; A=[z for z in range(n) if z not in B]
        A=set(r.sample(A,r.randint(1,len(A)))); B=set(r.sample(B,r.randint(1,len(B))))
        g={x:F(r.randint(-2,2)) for x in A|B}; s2+=case(D,n,g,A,B)
    print('own sample: 400 trees, equal gates',s2)
    E=[(0,2),(1,2),(2,3),(3,4),(4,5),(4,6)]; D=dist(7,E); e,u=solve(D,{0:F(0),1:F(0),5:F(1),6:F(1)})
    print('worked example',e,u(2),u(3),u(4),R(D,{0,1},2),R(D,{5,6},4),D[2][4])
    assert e==4*F(1,6)**2+2*F(1,3)**2==F(1,3)
    for N in (0,1,10,100):
        m=N+2; D=[[0 if i==j else (1 if 0 in (i,j) else 2) for j in range(m+1)] for i in range(m+1)]
        v=[F(0),F(1)]+[F(3)]*N; c=sum(v)/m; en=sum((x-c)**2 for x in v)
        if N<=10: assert solve(D,dict(enumerate(v,1)))[0]==en
        assert 13-en==F(25,m)==m*(c-3)**2; print('star',N,en,13-en)
