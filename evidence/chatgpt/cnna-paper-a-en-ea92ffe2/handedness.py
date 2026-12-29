"""Exact packet and 2-by-2 matrix tests using a+b sqrt(D), without rounding."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

def scalar(a):
    return Q(a), Q()

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def neg(x):
    return -x[0],-x[1]

def sub(x,y):
    return add(x,neg(y))

def mul(x,y):
    return x[0]*y[0]+D*x[1]*y[1],x[0]*y[1]+x[1]*y[0]

def inner(x,y):
    return add(mul(x[0],y[0]),mul(x[1],y[1]))

def prod(A,B):
    return tuple(tuple(inner(row,col) for col in zip(*B)) for row in A)

def minus(A,B):
    return tuple(tuple(sub(a,b) for a,b in zip(u,v)) for u,v in zip(A,B))

def scale(x,u):
    return tuple(mul(x,a) for a in u)

def advance(X):
    a,b=X
    return (tuple(sub(p,q) for p,q in zip(scale(c,a),scale(s,b))),
            tuple(add(p,q) for p,q in zip(scale(s,a),scale(c,b))))

def read(u,v,B,A):
    row=tuple(add(inner(u,b),inner(v,a)) for b,a in zip(B,A))
    return inner(row,row)

o=scalar(0)
t=scalar(1)
h=scalar(Q(1,2))
four=scalar(4)
z=(o,o)
e=(t,o)
f=(o,t)
unit=(e,f)
P=(e,z)
def apply(B,A):
    return (read(e,f,B,A),read(f,e,B,A),read(e,z,B,A),read((t,t),(h,h),B,A))

def test(c0,D0,sign,L):
    global c,s,D
    D=D0
    c=scalar(c0)
    s=(Q(),Q(sign)) if D else o
    assert add(mul(c,c),mul(s,s))==t
    if L is not None:
        off=neg(mul(h,s))
        W=((scalar(L),off),(off,scalar(1-L)))
        assert prod(W,W)==W
        R=prod(minus(P,minus(unit,P)),minus(W,minus(unit,W)))
        assert R==((c,neg(s)),(s,c))
        C=minus(prod(P,W),prod(W,P))
        square=prod(C,C)
    X={a:((h,o),(o,mul(scalar(a),h))) for a in (1,-1)}
    for n in range(6):
        Y={a:advance(x) for a,x in X.items()}
        M={a:apply(Y[a],X[a]) for a in X}
        delta=sub(M[1][0],M[-1][0])
        assert delta==s and add(M[1][0],M[-1][0])==t
        assert M[1][2:]==M[-1][2:]
        if L is not None:
            v=mul(delta,delta)
            assert v==scalar(4*L*(1-L))
            assert ((v,o),(o,v))==tuple(scale(neg(four),r) for r in square)
        for i,j in [((2,-1),(3,2)),((Q(-1,3),Q(1,2)),(2,0))]:
            r,tap=tuple(map(scalar,i)),tuple(map(scalar,j))
            de=scalar(i[0]*j[1]-i[1]*j[0])
            gap=sub(read(r,tap,Y[1],X[1]),read(r,tap,Y[-1],X[-1]))
            assert gap==mul(s,de)
            if L is not None:
                v=mul(gap,gap)
                assert ((v,o),(o,v))==tuple(scale(mul(neg(four),mul(de,de)),r) for r in square)
        for a in X:
            assert M[a][0]==M[-a][1]
            u,v=X[a][0],Y[a][0]
            assert mul(four,inner(u,v))==c
            area=sub(mul(u[0],v[1]),mul(u[1],v[0]))
            assert mul(four,area)==mul(scalar(-a),delta)
        X=Y

cases=0
for q,r,k in product(range(2,9),range(3,12),range(1,9)):
    if r<=q:
        continue
    L=Q((r-q)*(q**(2*k)-1),(q+1)*(r-1)*q**(2*k))
    for sign in (-1,1):
        test(2*L-1,4*L*(1-L),sign,L)
    cases+=1
for c0,d0 in [(0,1),(1,0),(-1,0)]:
    for sign in ([-1,1] if d0 else [1]):
        test(Q(c0),Q(d0),sign,None)
print("PASS",cases,"sector triples,",2*6*cases,"orientation/slot trials with both preparations")
print("PASS 4 axial phases x 6 slots including the blind cases")
print("PASS swapped taps, single tap, collinear taps, real dot and determinant, direct projector matrices for sector phases")
print("PASS two further rational tap pairs of determinants 7 and -1, including scaled commutator identity")
