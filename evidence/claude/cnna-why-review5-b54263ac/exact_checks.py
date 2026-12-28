# Claude, Review 5: independent exact checks
from fractions import Fraction as F
import random, itertools, time
rnd=random.Random(5)
def solve(A,b):
    n=len(A); M=[r[:]+[x] for r,x in zip(A,b)]
    for i in range(n):
        p=next(k for k in range(i,n) if M[k][i]!=0); M[i],M[p]=M[p],M[i]
        d=M[i][i]; M[i]=[x/d for x in M[i]]
        for k in range(n):
            if k!=i and M[k][i]!=0:
                f=M[k][i]; M[k]=[x-f*y for x,y in zip(M[k],M[i])]
    return [r[-1] for r in M]
def minenergy(edges,fix):
    V=sorted({v for e in edges for v in e},key=str); fr=[v for v in V if v not in fix]; ix={v:i for i,v in enumerate(fr)}
    A=[[F(0)]*len(fr) for _ in fr]; b=[F(0)]*len(fr)
    for x,y in edges:
        for p,q in ((x,y),(y,x)):
            if p in ix:
                A[ix[p]][ix[p]]+=1
                if q in ix: A[ix[p]][ix[q]]-=1
                else: b[ix[p]]+=fix[q]
    s=solve(A,b); u=dict(fix); u.update({v:s[ix[v]] for v in fr})
    return sum((u[x]-u[y])**2 for x,y in edges)
def tree(q,depth,start=()):
    edges=[];lev=[start]
    for d in range(depth):
        new=[]
        for w in lev:
            for c in range(q): edges.append((w,w+(c,))); new.append(w+(c,))
        lev=new
    return edges,lev
ok=0
for _ in range(300):
    q=rnd.randint(2,6); f=[F(rnd.randint(-9,9),rnd.randint(1,5)) for _ in range(q)]; g=[F(rnd.randint(-9,9),rnd.randint(1,5)) for _ in range(q)]
    a,b=sum(f)/q,sum(g)/q
    ok+= sum(x*y for x,y in zip(f,g))==q*a*b+sum((x-a)*(y-b) for x,y in zip(f,g))
print("haar identity",ok,"/300")
for q in (2,3,4):
    out=[];pred=[]
    for n in range(0,4 if q<4 else 3):
        A=[F(k) for k in range(q)]; m=sum(A)/q; A=[x-m for x in A]
        e,lev=tree(q,n+1); e.append(('up',()))
        out.append(minenergy(e,{w:A[w[0]] for w in lev})/sum(x*x for x in A)); pred.append(1/sum(F(1,q**j) for j in range(n+1)))
    print("q",q,"finite factor",[str(x) for x in out],"= 1/sum q^-j:",out==pred,"limit",F(q-1,q))
# block sitting one level below the top: same factor, independent of the block's level
q=2; e,lev=tree(q,4); A=[F(1),F(-1)]
fix={w:(A[w[1]] if w[0]==0 else F(0)) for w in lev}
print("block at level 1, 2 further levels:",minenergy(e,fix)/2, "expected",1/sum(F(1,2**j) for j in range(3)))
C=lambda w:[w[1],w[2],w[0]]
def O(w): a,b=C(w),C(C(w)); return [x-y for x,y in zip(a,b)]
M=lambda w:[w[0],w[2],w[1]]
print("quarter turn",all((lambda w:O(O(w))==[-3*x for x in w] and O(M(w))==[-x for x in M(O(w))] and sum(x*x for x in O(w))==3*sum(x*x for x in w))([a,b,-a-b]) for a,b in itertools.product(range(-6,7),repeat=2)))
r=F(3,7); G=lambda m,j: r*(j+1)*(m-j)/F(m) if j>=0 else F(0)
print("window level",all(G(m,j)+G(m,j-1)==r+2*r*j*F(m-j,m) for m in range(1,40) for j in range(0,m+1)), "at j=m equals r:",all(G(m,m)+G(m,m-1)==r for m in range(1,40)))
def step(k,l,x,p):
    d=1+k*k*l; a=(1-k*k*l)/d; b=2*k/d; return a*x+b*p, a*p-l*b*x
def cay():
    k,l,x,p=[F(rnd.randint(-9,9),rnd.randint(1,9)) for _ in range(4)]
    if 1+k*k*l==0: return True
    z=step(k,l,x,p); return z[1]**2+l*z[0]**2==p*p+l*x*x
print("cayley",all(cay() for _ in range(500)))
bad=0
for _ in range(500):
    t=F(rnd.randint(-9,9),rnd.randint(1,9)); z=((1-t*t)/(1+t*t),2*t/(1+t*t)); u=[rnd.randint(-3,3) for _ in range(2)]; v=[rnd.randint(-3,3) for _ in range(2)]
    def R(s):
        a=(u[0],s*u[1]); b=(v[0],s*v[1]); w=(z[0]*b[0]-z[1]*b[1],z[0]*b[1]+z[1]*b[0]); return (a[0]+w[0])**2+(a[1]+w[1])**2
    det=u[0]*v[1]-u[1]*v[0]
    bad+= (R(1)!=R(-1))!=(z[1]*det!=0)
print("analyzer mismatches",bad,"/500")
ed=[(0,1),(1,2),(2,3)]
print("E_A",minenergy(ed,{0:F(0),3:F(1)}),"E_B(h=1/2)",minenergy(ed,{0:F(0),1:F(1,2),3:F(1)}),"E_B(h=1/4)",minenergy(ed,{0:F(0),1:F(1,4),3:F(1)}))
