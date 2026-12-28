# Claude, Paper A review: exact finite model of the sibling-complement reconstruction
from fractions import Fraction as F
import random
rnd=random.Random(11)
def cone(v,depth):  # nodes of the q-ary cone below v down to total depth
    out=[v]; lev=[v]
    while len(lev[0])<depth: lev=[w+(c,) for w in lev for c in range(q)]; out+=lev
    return out,lev
def harmonic(v,data,depth):
    # harmonic extension of leaf data inside cone(v), no edge above v (balanced data)
    R=[F(0)]; 
    for j in range(depth): R.append(F(1)/(q*(1/(1+R[-1])))) # resistance from a node at height j+1 down to its leaves
    val={}
    nodes,leaves=cone(v,depth)
    for w in leaves: val[w]=data[w]
    for w in sorted(nodes,key=len,reverse=True):
        if w not in val: val[w]=sum(val[w+(c,)] for c in range(q))/q
    # value of a free node at height j is the mean of its leaves; interior solution by downward pass
    u={v:sum(data[w] for w in leaves)/len(leaves)}
    for w in sorted(nodes,key=len):
        if w==v: continue
        h=depth-len(w); p=u[w[:-1]]
        u[w]=(p*R[h]+val[w])/(1+R[h])
    return u
def grad(u,edges): return [u.get(e[:-1],F(0))-u.get(e,F(0)) for e in edges]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def basis(v,depth,edges):
    _,L=cone(v,depth); B=[]
    for w in L[:-1]:
        d={x:F(0) for x in L}; d[w]=F(1); d[L[-1]]=F(-1)
        u=harmonic(v,d,depth)
        # check harmonic at interior nodes
        for n in cone(v,depth)[0]:
            if len(n)<depth:
                s=sum(u[n]-u[n+(c,)] for c in range(q))+((u[n]-u[n[:-1]]) if n!=v else 0); assert s==0
        g=grad(u,edges) if v==() else [ (u[e[:-1]]-u[e]) if (e[:-1] in u and e in u) else F(0) for e in edges]
        for b in B:
            k=dot(g,b)/dot(b,b); g=[x-k*y for x,y in zip(g,b)]
        assert dot(g,g)!=0; B.append(g)
    return B
def proj(B,x):
    y=[F(0)]*len(x)
    for b in B:
        k=dot(x,b)/dot(b,b); y=[s+k*t for s,t in zip(y,b)]
    return y
sub=lambda a,b:[x-y for x,y in zip(a,b)]; add=lambda a,b:[x+y for x,y in zip(a,b)]
for q,depth in ((2,3),(3,2),(4,2)):
    nodes,_=cone((),depth); edges=[n for n in nodes if n]+['outside']*3
    E=[e for e in edges]
    ed=[e for e in E if e!='outside']; pad=3
    Bv=[b+[F(0)]*pad for b in basis((),depth,ed)]; Bc={c:[b+[F(0)]*pad for b in basis((c,),depth,ed)] for c in range(q)}
    n=len(ed)+pad; ok=0; blind=0; T=60
    for _ in range(T):
        x=[F(rnd.randint(-9,9),rnd.randint(1,4)) for _ in range(n)]
        P=lambda y:proj(Bv,y); C=lambda c,y:proj(Bc[c],y); D=lambda c,y:sub(P(y),C(c,y))
        c,d=rnd.sample(range(q),2); a1,a2=D(c,x),D(d,x)
        t =P(C(c,x))==C(c,x)==C(c,P(x)) and not any(C(c,C(d,x))) and D(c,C(d,x))==C(d,x)
        t&=D(c,a2)==sub(sub(P(x),C(c,x)),C(d,x)) and P(x)==sub(add(a1,a2),D(c,a2))
        t&=P(x)==add(a1,C(c,a2))                       # decoder that uses only the two readings
        r1,r2=sub(x,C(c,x)),sub(x,C(d,x)); t&= x==add(r1,C(c,r2)) # two global residuals, siblings are edge disjoint
        core=P(x)
        for k in range(q): core=sub(core,C(k,x))
        t&=all(not any(C(k,core)) for k in range(q)); ok+=t
        y=C(c,x); blind+= any(y) and not any(D(c,y))   # one complement alone misses the child component
    dimcore=len(Bv)-sum(len(Bc[c]) for c in range(q))
    print("q",q,"depth",depth,"ok",ok,"/",T,"dim parent",len(Bv),"dim core",dimcore,"= q-1:",dimcore==q-1,"single complement blind",blind)
# domain box
print("box:", all(F(4)**k*F(1,2**k)**2==1 and F(4)**(2*k)*F(1,4**k)**2==1 for k in range(40)))
