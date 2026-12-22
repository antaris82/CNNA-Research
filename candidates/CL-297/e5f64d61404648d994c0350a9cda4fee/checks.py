from fractions import Fraction as Q
from itertools import product
import math, random

count=0
def check(x):
    global count
    assert x
    count+=1

def addr(c):
    return 2*c if c>=0 else -2*c-1

def pair(a,b):
    # Diagonal enumeration: (0,0),(1,0),(0,1),(2,0),...
    t=a+b
    return t*(t+1)//2+b

def code(x):
    p,c,n,a,b=x
    return 8*pair(addr(c),n)+4*p+2*a+b

def route(x):
    p,c,n,a,b=x
    if (a,b)==(0,0): return p,c+1,n,a,b
    if (a,b)==(1,1): return p,c-1,n,a,b
    if (a,b)==(1,0): return p,c,n+1,a,b
    return (p,c,n-1,a,b) if n else (p,c,0,1,0)

def back(x):
    p,c,n,a,b=x
    if (a,b)==(0,0): return p,c-1,n,a,b
    if (a,b)==(1,1): return p,c+1,n,a,b
    if (a,b)==(0,1): return p,c,n+1,a,b
    return (p,c,n-1,a,b) if n else (p,c,0,0,1)

def physical(x):
    p,c,n,_,_=x
    return c-n-(1-p),c+n+1

def hit(x): return x[2:]==(0,0,1)
def exit_hit(x): return x[2:]==(0,1,0)

ports=list(product(range(2),range(-12,13),range(13),range(2),range(2)))
check(len({code(x) for x in ports})==len(ports))
for x in ports:
    y=route(x)
    check(back(y)==x)
    check(route(back(x))==x)
    check(y[0]==x[0])
    check(abs(y[1])<=abs(x[1])+1 and y[2]<=x[2]+1)
    check(exit_hit(y)==hit(x))
    c,d=physical(x)
    if hit(x):
        check(physical(y)==(c,d))
    else:
        check(physical(y)==(c+1-2*x[3],d+1-2*x[4]))

def put(d,k,v):
    d[k]=d.get(k,Q(0))+v
    if d[k]==0: del d[k]

def rot(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))

def matrix(t):
    a,b=rot(t); return ((a,-b),(b,a))

def coin(f,u,v):
    A,B=matrix(u),matrix(v)
    g={}
    for (p,c,j,a,b),x in f.items():
        for i,k in product(range(2),repeat=2):
            put(g,(p,c,j,i,k),A[i][a]*B[k][b]*x)
    return g

def coin_separate(f,u,v):
    B=matrix(v); A=matrix(u); g={}; h={}
    for (p,c,j,a,b),x in f.items():
        for k in range(2): put(g,(p,c,j,a,k),B[k][b]*x)
    for (p,c,j,a,b),x in g.items():
        for i in range(2): put(h,(p,c,j,i,b),A[i][a]*x)
    return h

def shift(f,rho):
    return {route(x):(-v if rho<0 and hit(x) else v) for x,v in f.items()}

def unshift(f,rho):
    return {back(x):(-v if rho<0 and exit_hit(x) else v) for x,v in f.items()}

def dot(f,g): return sum((v*g.get(k,Q(0)) for k,v in f.items()),Q(0))
rng=random.Random(297)
for i in range(96):
    u=Q(rng.randrange(-4,5),rng.randrange(1,8))
    v=Q(rng.randrange(-4,5),rng.randrange(1,8))
    rho=(-1)**i
    # finite packets include both relative parities, boundary and interior
    X={}; Y={}
    for k in range(18):
        a=(rng.randrange(2),rng.randrange(-3,4),rng.randrange(4),rng.randrange(2),rng.randrange(2))
        put(X,a,Q(rng.randrange(-5,6),rng.randrange(1,7)))
        put(Y,a,Q(rng.randrange(-5,6),rng.randrange(1,7)))
    for n in range(4):
        C=coin(X,u,v); D=coin(Y,u,v)
        check(C==coin_separate(X,u,v))
        check(D==coin_separate(Y,u,v))
        T=shift(C,rho); U=shift(D,rho)
        check(coin(unshift(T,rho),-u,-v)==X)
        check(coin(unshift(U,rho),-u,-v)==Y)
        check(dot(T,T)==dot(X,X))
        check(dot(U,U)==dot(Y,Y))
        check(dot(T,U)==dot(X,Y))
        for a,w in T.items():
            if exit_hit(a):
                check(w==rho*C[back(a)])
        X,Y=T,U

# Cross-scaled normalized moment: exact rational random signed times, unequal weights.
for _ in range(800):
    def samples(n):
        return [(Q(rng.randrange(-25,26)),Q(rng.randrange(0,8),rng.randrange(1,9))) for i in range(n)]
    L=samples(rng.randrange(1,12)); K=samples(rng.randrange(1,12))
    M=sum(w for t,w in L); R=sum(w for t,w in K)
    A=sum(t*w for t,w in L); B=sum(t*w for t,w in K)
    P=sum(abs(t)*w for t,w in L); T=sum(abs(t)*w for t,w in K)
    check(abs((A+B)*M-A*(M+R))<=T*M+P*R)
    if M>0:
        check(abs((A+B)/(M+R)-A/M)<=Q(T*M+P*R,M*(M+R)))
for n in range(1,100):
    # Vanishing mass with nonvanishing moment; a mass-only test is insufficient.
    check(Q(1,n)*n==1)
    # Integral-comparison plus elementary telescoping: exact finite sums.
    check(sum(Q(1,k**4) for k in range(n+1,n+101)) <= Q(1,3*n**3))
    check(sum(Q(1,k**3) for k in range(n+1,n+101)) <= Q(1,2*n*n))
print("EXACT_RATIONAL_PASS",count)

# Separately labelled floating analytic controls of the existing two-band scattering
# equations. Not a replay or a certified rounding error bound.
def parameters(P):
    lam=(P-1)/(P**3)
    a=1-8*lam*(1-lam)
    return a,math.sqrt(1-a*a)

def mode(P,k):
    a,m=parameters(P)
    w=math.acos(a*math.cos(k)); e=math.sin(w); p=a*math.sin(k); v=p/e
    return w,e,p,v,m

def root(P1,P2,K,k):
    target=mode(P1,k)[0]+mode(P2,K-k)[0]
    def f(x):return mode(P1,x)[0]+mode(P2,K-x)[0]-target
    # Locate bracket away from known root by a coarse periodic scan.
    lo=k+1e-7
    prev=f(lo)
    for j in range(1,2049):
        hi=k+1e-7+j*(2*math.pi-2e-7)/2048; curr=f(hi)
        if curr*prev<0:
            for _ in range(62):
                mid=(lo+hi)/2; val=f(mid)
                if val*prev>0:lo=mid; prev=val
                else:hi=mid
            return (lo+hi)/2
        lo=hi; prev=curr
    raise AssertionError("missing separated second branch")

numerical=0
def close(a,b,tol=1e-10):
    global numerical
    assert abs(a-b)<=tol*(1+abs(a)+abs(b)),(a,b)
    numerical+=1

def data(P1,P2,K,k):
    w,e,p,v,m=mode(P1,k); W,E,P,V,M=mode(P2,K-k)
    g=e*E-p*P; o=p*E-e*P
    l=math.sqrt((1-v)*(1+V))/2
    r=math.sqrt((1+v)*(1-V))/2
    return w+W,g,o,v-V,m*M,l,r

for P1,P2 in [(8,8),(8,16),(16,8),(12,24)]:
  for K in [0.2,0.5,0.8]:
    for k in [K+0.15,K+0.35,K+0.55,K+0.85]:
      kp=root(P1,P2,K,k)
      W,g,o,s,mm,l,r=data(P1,P2,K,k)
      Wp,gp,op,sp,mmp,lp,rp=data(P1,P2,K,kp)
      assert s>0 and sp<0 and o>0
      close(Wp,W); close(gp,g); close(op,-o); close(mmp,mm)
      for rho in [-1,1]:
        # D includes a relative phase of modulus one. Cancel it locally;
        # B computed with the same phase convention at each branch.
        D=l-rho*r; Dp=lp-rho*rp
        R=-D/Dp
        close(R*R,s/(-sp))
        close(D+R*Dp,0)
        B=l+R*lp
        close(B*B/s,(g+rho*mm)/(2*o))
print("SCATTER_NUMERIC_PASS",numerical)
