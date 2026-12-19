"""Independent rational checks on the two-cut orbit, Gram data and adaptive boundary."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("run without -O")

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def mv(M,x):
    return tuple(dot(row,x) for row in M)

def reflect(M,x):
    return tuple(2*a-b for a,b in zip(mv(M,x),x))

def run(x,W):
    for M in W:
        x=reflect(M,x)
    return x

def minus(x,y):
    return tuple(a-b for a,b in zip(x,y))

def times(a,x):
    return tuple(a*b for b in x)

def rank(M):
    rows=[list(row) for row in M]
    n=0
    for j in range(len(rows[0])):
        k=next((k for k in range(n,len(rows)) if rows[k][j]),None)
        if k is None:
            continue
        rows[n],rows[k]=rows[k],rows[n]
        r=rows[n]
        r[:]=[v/r[j] for v in r]
        for k,r2 in enumerate(rows):
            if k!=n:
                r2[:]=minus(r2,times(r2[j],r))
        n+=1
    return n

z,e=Q(0),Q(1)
v=(e,-e,z,z)
ell=(z,z,e,e)
source=minus(v,ell)
count=0
for P in range(3,27):
    l=Q(1,P*P)
    d=-Q(1,P-1)
    g=Q(P-1,P**3)
    c=-Q(1,P**3)
    G=((e,d,l,-l*d),(d,e,l*d,-l),(l,l*d,l*(1-d),z),(-l*d,-l,z,l*(1-d)))
    base=((e,z,l,z),(z,e,z,-l),(z,z,z,z),(z,z,z,z))
    A=((z,z,z,z),(z,z,z,z),(g/l,c/l,e,z),(z,z,z,z))
    B=((z,z,z,z),(z,z,z,z),(z,z,z,z),(-c/l,-g/l,z,e))
    def energy(x):return dot(x,mv(G,x))
    def contrast(x):return dot(v,mv(G,x))
    assert reflect(A,source)==times(-1,source)
    post=run(source,(A,base,A))
    collective=(z,z,e,-e)
    assert dot(post,mv(G,collective))**2==4*l*(1-l)*energy(source)*energy(collective)
    # A norm-preserving choice can change a cross pairing.
    u=(z,z,e,z)
    w=times(2,u)
    assert reflect(A,u)==u and reflect(B,w)==times(-1,w)
    assert energy(u)==energy(reflect(A,u)) and energy(w)==energy(reflect(B,w))
    assert dot(u,mv(G,w))!=dot(reflect(A,u),mv(G,reflect(B,w)))
    probes=[run(v,seq) for seq in [(),(A,),(B,),(A,base)]]
    assert rank(probes)==4
    if P==3:
        s=(e,e,z,z)
        x=minus(minus(s,mv(A,s)),mv(B,s))
        assert energy(x)>0 and all(contrast(run(x,seq))==0 for seq in [(),(A,),(B,),(base,)])
        assert contrast(run(x,(base,A)))!=0
    for W in product((base,A,B),repeat=3):
        x=source
        states=[]
        for j in range(5):
            states.append(x)
            x=run(x,W)
        assert rank(states)==rank(states[1:])
        assert run(run(source,W),reversed(W))==source
        count+=1
    a=1-8*g*(1-g)
    gram=[[a**abs(i-j) for j in range(5)] for i in range(5)]
    assert rank(gram)==5
    assert [x-a*y for x,y in zip(*gram[:2])]==[1-a*a,z,z,z,z]
print(count,"word tests, 24 transfer, rigidity and five-state outlet controls, ternary sharpness PASS")
for P in range(3,81):
    l,mu,off=Q(1,P*P),Q(P-2,P**3),-Q(1,P-1)
    g=l*(1-off)
    # Schur complement after eliminating the visible Gram block.
    plus,minus=g-l*l*(1+off),g-l*l*(1-off)
    assert (plus,minus)==(g*(1-mu),g*(1-l))
    assert plus*minus>0
    assert (plus+minus,plus*minus)!=(l*(1-l)+mu*(1-mu),l*(1-l)*mu*(1-mu))
print("78 Schur complement checks in the supplied basis PASS")
