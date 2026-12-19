from fractions import Fraction as Q
import itertools

def mul(A,x):
    return tuple(sum(a*b for a,b in zip(row,x)) for row in A)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

zero = Q(0)
one = Q(1)
n = 0
for P in range(3,81):
    lam = Q(1,P*P)
    mu = Q(P-2,P**3)
    off = -Q(1,P-1)
    diagonal = Q(P,P-1)*lam
    G = ((one,off,lam,-lam*off),(off,one,lam*off,-lam),
         (lam,lam*off,diagonal,zero),(-lam*off,-lam,zero,diagonal))
    r = 1/lam
    a = (lam+mu)/2
    c = (mu-lam)/2
    B = ((one,zero,lam,zero),(zero,one,zero,-lam),(zero,zero,zero,zero),(zero,zero,zero,zero))
    I = ((zero,zero,zero,zero),(zero,zero,zero,zero),(a*r,c*r,one,zero),(zero,zero,zero,zero))
    J = ((zero,zero,zero,zero),(zero,zero,zero,zero),(zero,zero,zero,zero),(-c*r,-a*r,zero,one))
    assert 0<mu<1 and 0<lam<1
    assert (1-off*off)*lam*(1-lam)*mu*(1-mu) > 0
    if P>=4:
        assert (1+off)*(1+off)-off*off > 0 and (1-off)*(1+2*off)>0
    init = (one,-one,Q(2),-Q(3))
    energy = dot(init,mul(G,init))
    for L in itertools.product((B,I,J),repeat=4):
        x=init
        for T in L:
            x=tuple(2*a-b for a,b in zip(mul(T,x),x))
        assert dot(x,mul(G,x)) == energy
        n+=1
print(f'{n} switched-word exact controls and 78 Gram/arity checks: PASS')
