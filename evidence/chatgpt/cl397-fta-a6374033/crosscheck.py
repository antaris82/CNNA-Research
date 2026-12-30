from fractions import Fraction as F
from itertools import product

O=(F(0),F(0))
U=(F(1),F(0))
I=(F(0),F(1))

def plus(x,y):
    return x[0]+y[0],x[1]+y[1]

def neg(x):
    return -x[0],-x[1]

def times(x,y):
    return x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1]

def sq(x):
    return x[0]**2+x[1]**2

def coefficients(a,rs):
    cs=[a]
    for r in rs:
        cs=[plus(x,times(neg(r),y)) for x,y in zip([O]+cs,cs+[O])]
    return cs

def evaluate(cs,z):
    x=O
    for v in reversed(cs):
        x=plus(times(x,z),v)
    return x

def descend(cs,r):
    q=[cs[-1]]
    for v in reversed(cs[1:-1]):
        q.append(plus(v,times(q[-1],r)))
    assert plus(cs[0],times(q[-1],r))==O
    return q[::-1]

def direct(z,a,rs):
    p=a
    for r in rs:
        p=times(p,plus(z,neg(r)))
    return p

def run():
    assert coefficients(U,[I,neg(I)]*2)==[U,O,plus(U,U),O,U]
    assert coefficients(U,[I,I,I,neg(I)])!=[U,O,plus(U,U),O,U]
    assert evaluate([U,O],I)!=O
    assert evaluate([U,O],neg(I))!=O
    assert sq(plus(U,neg(I)))==2
    orders=errors=0
    roots=[O,I,neg(I),U,(F(1,3),F(-2,5))]
    for n in range(1,6):
        for rs in product(roots,repeat=n):
            for a in [U,(F(2),F(-1))]:
                cs=coefficients(a,rs)
                assert len(cs)==n+1 and cs[-1]==a
                d=cs
                for r in rs[::-1]:
                    d=descend(d,r)
                assert d==[a]
                z=(F(-1,4),F(5,7))
                assert evaluate(cs,z)==direct(z,a,rs)
                orders+=1
            if rs[0]!=O and rs[0]!=I:continue
            B=1+sum(1+abs(r[0])+abs(r[1]) for r in rs)
            m=0
            while 2**m<1+2*B:m+=1
            for i in [0,1,3]:
                j=2+(i+1)*n
                k=j+m*n
                step=F(1,2**k)
                approx=[plus(r,(((-1)**t)*step,F(0))) for t,r in enumerate(rs)]
                for z in [(B,F(0)),approx[-1],(F(-1,4),F(5,7))]:
                    assert sq(z)<=B*B
                    error=plus(evaluate(coefficients(U,rs),z),neg(direct(z,U,approx)))
                    assert sq(error)<=F(1,2**(2*j))
                    errors+=1
    print('ordered polynomial factorizations and reverse deflations',orders)
    print('perturbed product checks within the common disc',errors)
    print('wrong multiplicity rejected, constant polynomial boundary checked')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled')
    run()
