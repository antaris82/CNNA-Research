# Claude, Paper A section 6: exact finite model of complements at two widths
# Sector S(v,q): edge functions on the q-ary cone below v, Kirchhoff sum zero at every vertex above the last level.
from fractions import Fraction as F
import random
def null(M,n):
    M=[r[:] for r in M]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; d=M[r][c]; M[r]=[x/d for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0:
                f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    out=[]
    for c in range(n):
        if c in piv: continue
        v=[F(0)]*n; v[c]=F(1)
        for i,pc in enumerate(piv): v[pc]=-M[i][c]
        out.append(v)
    return out
def rank(M):
    M=[r[:] for r in M]; r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(r+1,len(M)):
            if M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[x-f*y for x,y in zip(M[i],M[r])]
        r+=1
    return r
dot=lambda a,b:sum(x*y for x,y in zip(a,b) if x and y)
def words(q,k):
    L=[()]
    for _ in range(k): L=[w+(c,) for w in L for c in range(q)]
    return L
def run(q,r,path,depth):
    E=[w for k in range(1,depth+1) for w in words(r,k)]; ix={e:i for i,e in enumerate(E)}; n=len(E)
    def sector(v,s):
        ed=[v+w for k in range(1,depth-len(v)+1) for w in words(s,k)]; loc={e:i for i,e in enumerate(ed)}; eq=[]
        for k in range(0,depth-len(v)):
            for w in words(s,k):
                row=[F(0)]*len(ed)
                for c in range(s): row[loc[v+w+(c,)]]+=1
                if k: row[loc[v+w]]-=1
                eq.append(row)
        B=[]
        for z in null(eq,len(ed)):
            b=[F(0)]*n
            for e,i in loc.items(): b[ix[e]]=z[i]
            for a in B:
                t=dot(b,a)/dot(a,a)
                if t: b=[x-t*y for x,y in zip(b,a)]
            B.append(b)
        return [(b,dot(b,b)) for b in B]
    def proj(B,x):
        y=[F(0)]*n
        for b,nn in B:
            t=dot(x,b)/nn
            if t: y=[s+t*u for s,u in zip(y,b)]
        return y
    sub=lambda a,b:[x-y for x,y in zip(a,b)]
    A={(k,s):sector(v,s) for k,v in (('u',()),('v',path)) for s in (q,r)}
    P=lambda k,s,x:proj(A[k,s],x); D=lambda s,x:sub(P('u',s,x),P('v',s,x))
    com=[];ok=True
    for i in range(n):
        x=[F(int(j==i)) for j in range(n)]
        c=sub(D(r,D(q,x)),D(q,D(r,x))); com.append(c)
        ok&= c==sub(P('u',q,P('v',r,x)),P('v',r,P('u',q,x)))
        ok&= P('u',r,P('u',q,x))==P('u',q,x) and P('v',r,P('v',q,x))==P('v',q,x) and P('u',q,P('v',q,x))==P('v',q,x)
        # fixed width: complement along the path and complement to the first child commute
    fixed=True
    B0=sector((0,),q); B1=sector((1,),q)
    Dc=lambda B,x:sub(P('u',q,x),proj(B,x))
    for i in range(0,n,max(1,n//25)):
        x=[F(int(j==i)) for j in range(n)]
        fixed&= Dc(B0,Dc(B1,x))==Dc(B1,Dc(B0,x)) and D(q,Dc(B1,x))==Dc(B1,D(q,x))
    print("q",q,"r",r,"path",path,"depth",depth,"edges",n,"identity",ok,"rank of commutator",rank(com),"fixed width commutes",fixed)
run(2,3,(0,),2); run(2,3,(1,),3); run(2,3,(0,1),3); run(3,4,(2,),2); run(2,4,(0,),2)
