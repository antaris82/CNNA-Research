# Claude: numerical check of the commutator eigenvalue in Theorem 5 (Paper A). Needs numpy.
# P_a = orthogonal projection onto edge flows inside the sector with zero sum at every sector
# node, the start included; boundary at finite depth N. Prediction for N -> infinity:
# [P,Q]^2 = -L(1-L) on a plane, L = (1-q^(-2k))(r-q)/((q+1)(r-1)), k = path length.
import numpy as np
def sector(q,start,N):
    out=[]; lev=[start]
    while len(lev[0])<N: lev=[w+(c,) for w in lev for c in range(q)]; out+=lev
    return out
def proj(E,idx):
    S=[idx[e] for e in E]; nodes=sorted({e[:-1] for e in E}); ni={n:i for i,n in enumerate(nodes)}
    A=np.zeros((len(nodes),len(S)))
    for j,e in enumerate(E):
        A[ni[e[:-1]],j]-=1
        if e in ni: A[ni[e],j]+=1
    P=np.zeros((len(idx),)*2); P[np.ix_(S,S)]=np.eye(len(S))-A.T@np.linalg.solve(A@A.T,A); return P
for q,r,path,Ns in [(2,3,(0,),range(2,7)),(2,3,(0,1),range(3,7)),(2,4,(1,),range(2,6)),(3,4,(2,),range(2,6))]:
    k=len(path); L=(1-q**(-2*k))*(r-q)/((q+1)*(r-1))
    for N in Ns:
        E,F=sector(q,(),N),sector(r,path,N); idx={e:i for i,e in enumerate(sorted(set(E)|set(F)))}
        P,Q=proj(E,idx),proj(F,idx); K=P@Q-Q@P; w=np.linalg.eigvalsh(K@K); w=w[w<-1e-9]; assert len(w)==2
        print(q,r,path,'depth',N,np.round(w,6),'limit',round(-L*(1-L),6))
