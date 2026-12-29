from fractions import Fraction as Q
from itertools import permutations, product

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))

def leaf(a):
    s=sum(a[1:],Q(0))/4
    return (Q(0),*(x-s for x in a[1:]))

def long(a):
    return sub(sub(a,(sum(a,Q(0))/5,)*5),leaf(a))

def act(a):
    return sub(long(a),leaf(a))

def metric(a,b):
    return dot(a,act(b))

u=(-4,1,1,1,1)
n=(0,3,-1,-1,-1)
x=(0,0,2,-1,-1)
y=(0,0,0,1,-1)
for order in permutations(range(1,5)):
    def perm(a):
        return tuple(a[i] for i in (0,*order))
    basis=list(map(perm,(u,n,x,y)))
    for i,a in enumerate(basis):
        assert sum(a)==0
        assert act(act(a))==a
        for j,b in enumerate(basis):
            assert dot(a,b)==([20,12,6,2][i] if i==j else 0)
            assert metric(a,b)==([20,-12,-6,-2][i] if i==j else 0)
    assert metric(basis[0],basis[0])/20+metric(basis[1],basis[1])/12==0

def centered(v):
    return tuple(t-sum(v,Q(0))/3 for t in v)

def cy(v):
    return (v[2],v[0],v[1])

def flip(v):
    return (v[0],v[2],v[1])

a=centered((1,0,0))
b=centered((0,1,-1))
assert tuple(3*t for t in a)==x[2:]
assert b==y[2:]
assert sub(cy(a),cy(cy(a)))==b
assert sub(cy(b),cy(cy(b)))==tuple(-3*t for t in a)
assert flip(a)==a and flip(b)==tuple(-t for t in b)
assert dot(a,a)==dot(b,b)/3==Q(2,3) and dot(a,b)==0
assert all(dot(w,n)==0 and dot(w,u)==0 for w in (x,y))
print('24 ordered star charts: raw Gram diagonal +20,-12,-6,-2, involution, null condition and transverse space.')
print('Centered ternary chart: correct squared scale 2/3, cyclic difference and mirror on a basis.')

def mul(A,B):
    return tuple(tuple(dot(row,col) for col in zip(*B)) for row in A)

def minus(A,B):
    return tuple(sub(a,b) for a,b in zip(A,B,strict=True))

def twice(A):
    return tuple(tuple(2*t for t in row) for row in A)

I=((1,0),(0,1))
P=((1,0),(0,0))
for s in [-1,1]:
    W=((Q(1,8),s*Q(7,8)),(s*Q(1,8),Q(7,8)))
    assert mul(W,W)==W
    C=minus(mul(P,W),mul(W,P))
    assert mul(C,C)==((Q(-7,64),0),(0,Q(-7,64)))
    R=mul(minus(twice(P),I),minus(twice(W),I))
    T1=mul(mul(P,R),P)
    T2=mul(mul(P,mul(R,R)),P)
    assert T2[0][0]==Q(1,8) and mul(T1,T1)[0][0]==Q(9,16)
    assert minus(T2,mul(T1,T1))==mul(mul(mul(P,R),minus(I,P)),mul(R,P))==((Q(-7,16),0),(0,0))
print('Rational coordinates with metric diag(1,7): both signs, C^2, T2, T1^2, complement return -7/16.')
