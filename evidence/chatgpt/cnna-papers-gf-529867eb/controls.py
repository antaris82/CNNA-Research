"""Finite models with exact rational arithmetic. No installed packages required."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import Counter
import json
assert __debug__
counts=Counter()
def check(k,ok):
    if not ok: raise ArithmeticError(k)
    counts[k]+=1
def dot(x,y):return sum((a*b for a,b in zip(x,y)),Q(0))
def mv(A,u):return [dot(r,u) for r in A]
def inv(A):
    n=len(A)
    m=[[Q(v) for v in r]+[Q(j==i) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if m[k][i])
        m[i],m[k]=m[k],m[i]
        m[i]=[x/m[i][i] for x in m[i]]
        for j in range(n):
            if i!=j:m[j]=[x-m[j][i]*y for x,y in zip(m[j],m[i])]
    return [r[n:] for r in m]
V=range(7)
E=range(1,7)
def legs(v):
    seen=set()
    while v:
        seen.add(v)
        v=(v-1)//2
    return seen
def path(x,y):return legs(x)^legs(y)
def lap(w):
    K=[[Q(0)]*7 for _ in V]
    for e in E:
        p=(e-1)//2
        for i,j,c in [(e,e,1),(p,p,1),(e,p,-1),(p,e,-1)]:K[i][j]+=Q(c)/w[e]
    return K
def sub(M,S):return [[M[x][y] for y in S] for x in S]
def green(a,w):
    rest=[x for x in V if x!=a]
    G=inv(sub(lap(w),rest))
    return [[Q(0) if a in (x,y) else G[rest.index(x)][rest.index(y)] for y in V] for x in V]
def energy(q,G):return dot(q,mv(G,q))
unit={e:Q(1) for e in E}
charges=[[Q(int(i==x)-int(i==y)) for i in V] for x,y in [(3,4),(1,5),(3,6),(0,0)]]
for a in V:
    G=green(a,unit)
    for x,y in product(V,repeat=2):
        check("R05 columns",G[x][y]==len(path(a,x)&path(a,y)))
        for m in [Q(-3,2),Q(0),Q(2)]:
            v=[m*(r[x]-r[y]) for r in G]
            drops={e:v[(e-1)//2]-v[e] for e in E}
            check("R07 dipole",{e for e in E if drops[e]}==(path(x,y) if m else set()) and sum(t*t for t in drops.values())==m*m*len(path(x,y)))
    for q,r in product(charges,repeat=2):
        for w in [Q(-1,3),Q(0),Q(2,5),Q(1),Q(5,4)]:
            mix=[w*x+(1-w)*y for x,y in zip(q,r)]
            check("R08 variance",w*energy(q,G)+(1-w)*energy(r,G)-energy(mix,G)==w*(1-w)*energy([x-y for x,y in zip(q,r)],G))
    for e,r in product(E,[Q(1,3),Q(1),Q(7,4)]):
        w={**unit,e:r}
        Gr=green(a,w)
        chi=[Q(e in path(a,x)) for x in V]
        for x,y in product(V,repeat=2):
            check("R09 rank one",Gr[x][y]-G[x][y]==(r-1)*chi[x]*chi[y])
        def dist(i,j):return Gr[i][i]+Gr[j][j]-2*Gr[i][j]
        for i,j,k,l in combinations(V,4):
            s=sorted([dist(i,j)+dist(k,l),dist(i,k)+dist(j,l),dist(i,l)+dist(j,k)])
            check("R14 quartet",s[1]==s[2])
        for q in charges:check("R08-R09 changed cost",energy(q,Gr)-energy(q,G)==(r-1)*dot(chi,q)**2)
        for S in [sorted(set(V)-{a}),sorted({3,6}-{a}),sorted({0,1,3,4}-{a})]:
            K=inv(sub(G,S));Kr=inv(sub(Gr,S));u=mv(K,[chi[x] for x in S]);z=dot([chi[x] for x in S],u)
            check("R11 leverage",0<=z<=1 and (not {e,(e-1)//2}<=(set(S)|{a}) or z==1))
            den=1+(r-1)*z
            check("R12 inverse",den>0 and all(Kr[i][j]==K[i][j]-(r-1)*u[i]*u[j]/den for i,j in product(range(len(S)),repeat=2)))
def mul(xs):
    a=Q(1)
    for x in xs:a*=x
    return a
for x,y,c in product(V,V,[Q(-2),Q(0),Q(1,3),Q(1),Q(3,2)]):
    cuts=[(e in legs(x))==(e in legs(y)) for e in E]
    check("B13 attenuation",mul(1 if k else c for k in cuts)==c**len(path(x,y)))
    for k in cuts:
        check("B15 same map",2*(c+(1-c)*k)==(1+c)+(1-c)*(1 if k else -1))
    for b in [Q(-1),Q(0),Q(1,2),Q(2)]:
        n=len(path(x,y));check("B14 composition",(b*c)**n==b**n*c**n)
for j in range(2,8):
    for v in product(range(-1,2),repeat=j):
        a=Q(sum(v),j)
        check("B28 split",dot(v,v)-j*a*a==sum((u-a)**2 for u in v))
        reads=[Q(j*x-sum(v),j-1) for x in v]
        check("B17-B19 frame",sum(reads)==0 and sum(bool(x) for x in reads)!=1 and Q(j-1,j)*dot(reads,reads)==dot(v,reads))
    check("B29 trace",sum(Q(1,j)**3 for _ in range(j))==Q(1,j)**2)
for t in [Q(i,8) for i in range(-16,17)]:
    A=(1+t)**2;B=(1-t)**2
    check("B05-B06 sign",A-B==4*t and (A-B)**2==4*2*(2*t*t) and (A-B)*A*B==4*t*(1-t*t)**2)
    for d in [Q(-2),Q(0),Q(1,2),Q(3)]:
        v=(d*(A-B)*B*(1+t),-d*(A-B)*A*(1-t))
        check("B04 tangent",dot(v,[1+t,1-t])==0 and dot(v,v)==d*d*(A-B)**2*A*B*(A+B))
        for s in [Q(0),Q(-2),Q(1,3)]:
            a,b=s*(1+t),s*(1-t)
            check("B04 scaling",(d*(a*a-b*b)*b*b*a,-d*(a*a-b*b)*a*a*b)==tuple(s**5*x for x in v))
    for u in [Q(0),Q(2,3),Q(1),Q(3)]:
        a=(1-u*u)/(1+u*u);b=2*u/(1+u*u)
        check("R34 turn",a*a+b*b==1 and (a==0)==(u==1))
        x=(1-t*t)/(1+t*t);y=2*t/(1+t*t)
        check("B11 Cayley",(a*x+b*y)**2+(a*y-b*x)**2==1)
        if x and y:
            c2=1/(x*x+(u*y)**2)
            drop=1+y*y-(1+c2*(u*y)**2)
            check("B24 normalized",drop==c2*x*x*y*y*(1-u*u) and (drop>0)==(u*u<1))
for i,j,h in product(range(1,6),range(1,6),range(5)):
    a,b,k=Q(i),Q(j),Q(h,4)
    t=k*a*a/(b*b)
    y=(-k*a,t*b)
    check("R25-R26 sharp",dot((a,b),y)==0 and (a+y[0])**2==(1-k)**2*a*a and b*b*dot(y,y)==k*k*a*a*(a*a+b*b))
    x,z=Q(i,3),Q(j,5)
    C=lambda u,v:2*u*v
    check("R22 mirror",C(x,z)-C(x,-z)==4*x*z and x*x+z*z==x*x+(-z)**2)
def slope(D,d,w):return d+D*(1-2*w)
def rate(D,d,w):return -2*w*(1-w)*slope(D,d,w)
for D,d,r in product([Q(0),Q(2),Q(5,4)],[Q(-1),Q(0),Q(1,2)],range(17)):
    w=Q(r,16)
    check("B09 convention",rate(D,2*d,w)==-4*w*(1-w)*slope(D/2,d,w))
check("B09 factor",rate(Q(2),Q(1),Q(3,4))==rate(Q(2),Q(1,2),Q(5,8))==0 and rate(Q(2),Q(1,2),Q(3,4))!=0)
check("B10 ensemble",Q(2,3)*rate(Q(1),Q(0),Q(1,4))==-Q(1,8) and Q(2,3)*Q(1,4)+Q(1,3)==Q(1,2))
check("R37 reopen",Q(1-4,1+4)==-Q(3,5))
vi,pi,wo,do=(1,0,0),(1,1,0),(1,0,0),(0,1,1)
sqdist=lambda v,w:2*sum((x-y)**2 for x,y in zip(v,w))
check("R38 obstruction",dot(vi,pi)==1 and dot(wo,do)==0 and sqdist(vi,pi)==2 and sqdist(wo,do)==6)
check("R02 harmonic extension",Q(1,2)**2*2==Q(1,2) and 2-Q(1,2)==2*Q(1,2)**2+1)
def rot(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def turn(x,y):
    return (x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0])
check("B11 finite example",turn(rot(Q(-1,5)),(Q(3,5),Q(4,5)))==(Q(56,65),Q(33,65)))
for n in range(1,18):
    for w in [[Q(1)]*n,[Q(j+2) for j in range(n)],[Q((j+1)**2) for j in range(n)]]:
        R=sum(1/x for x in w)
        t=Q(0);state=(Q(1),Q(0));cost=Q(0)
        for x in w:
            d=1/(R*x)
            f=d/(1+t*(t+d))
            cost+=x*f*f
            t+=d
            state=turn(rot(f),state)
            check("R12 telescope",state==rot(t))
        check("R12 block",t==1 and state==(0,1) and Q(1,2)<=R*cost<=1)
for k in range(1,10):
    c,s=rot(Q(k,11))
    def contact(x,y,u=Q(0)):
        a,b=turn((c,s),(x,y))
        r,t=turn((c,s),(a,u))
        return r,b,t
    a,b,u=contact(s,c)
    check("R29 closed return",(a,b,u)==(0,1,0) and contact(a,b)==(-c*s,c,-s*s))
from itertools import permutations
perms=list(permutations(range(3)))
ct=Counter()
for f,g,k in product(perms,repeat=3):
    links=[[(3*j+i,3*((j+1)%3)+p[i]) for i in range(3)] for j,p in enumerate((f,g,k))]
    trace=Q(0)
    for i in range(9):
        col=[Q(j==i) for j in range(9)]
        for edge in links:
            v=[Q(0)]*9
            for x,y in edge:v[x]=(col[x]-col[y])/2;v[y]=-v[x]
            col=v
        trace+=col[i]
    fixed=sum(k[g[f[i]]]==i for i in range(3))
    check("B12 ordered trace",trace==-Q(fixed,8))
    ct[fixed]+=1
check("B12 classes",ct=={0:72,1:108,3:36})
for xs,expected in [([1,4,8],1),([1,4,1],2),([12]*3,6)]:
    dc=lambda p:(xs[p[0]]-xs[p[1]],xs[p[1]]-xs[p[2]])
    for p in perms:check("B12 signed ambiguity",sum(dc(a)==dc(p) for a in perms)==expected)
print(json.dumps(dict(total=sum(counts.values()),groups=dict(counts),status='PASS'),sort_keys=True,indent=2))
