"""Claude: independent check of the matched-response loops (own model, no code from the author).
2D_k = I - S_k is an integer matrix; ranks are computed modulo two 31-bit primes and must agree."""
import itertools, numpy as np, sympy as sp
PR=[2147483629,2147483587]
def span(ms,p):
    rows=[];piv=[];keep=[]
    for m in ms:
        v=[int(x)%p for x in m.ravel()]
        for r,c in zip(rows,piv):
            if v[c]:
                f=v[c]; v=[(a-f*b)%p for a,b in zip(v,r)]
        c=next((i for i,x in enumerate(v) if x),None)
        if c is None: continue
        q=pow(v[c],-1,p); rows.append([a*q%p for a in v]); piv.append(c); keep.append(m)
    return keep
def br(a,b,p): return (a.dot(b)-b.dot(a))%p
def pairs(B,p): return [br(a,b,p) for a,b in itertools.combinations(B,2)]
def lie(G,p):
    B=span(G,p)
    while True:
        C=span(B+pairs(B,p),p)
        if len(C)==len(B): return B
        B=C
def loop(N,h):
    n=len(h);G=[]
    for k in range(N):
        g=range(n) if k<N-1 else h; S=np.eye(N*n,dtype=object)
        for u in range(n):
            i,j=k*n+u,((k+1)%N)*n+g[u]; S[i,i]=S[j,j]=0; S[i,j]=S[j,i]=1
        G.append(np.eye(N*n,dtype=object)-S)
    return G
def dims(N,h):
    out=set()
    for p in PR:
        B=lie(pairs(loop(N,h),p),p); out.add((len(B),len(span(pairs(B,p),p))))
    assert len(out)==1; return out.pop()
def law(N,cyc):
    roots={sp.Rational(k,n) for n in cyc for k in range(n)}; so=lambda m:m*(m-1)//2 if m>2 else 0
    return sum(so(N-1) if r==0 else so(N) if r==sp.Rational(1,2) else (N*N-1 if r<sp.Rational(1,2) else 0) for r in roots)
if __name__=='__main__':
    for N,c in [(3,(1,1,1)),(3,(2,1)),(3,(3,)),(3,(4,)),(3,(5,)),(3,(2,2)),(3,(3,2)),(3,(6,)),(4,(2,)),(4,(3,)),(4,(4,)),(5,(3,)),(4,(3,1)),(5,(2,1))]:
        h=[];o=0
        for n in c: h+=[o+(x+1)%n for x in range(n)]; o+=n
        full,der=dims(N,tuple(h)); print('blocks',N,'holonomy cycles',c,'Lie',full,'derived',der,'law',law(N,c)); assert der==law(N,c)
