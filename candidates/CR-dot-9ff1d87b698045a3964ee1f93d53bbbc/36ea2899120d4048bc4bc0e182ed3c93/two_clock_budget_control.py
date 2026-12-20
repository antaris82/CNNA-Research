from fractions import Fraction as F
from itertools import product

def add(x, y):
    return tuple(a+b for a,b in zip(x,y))

def reflection(m, x):
    return tuple(2*sum(t*r for t,r in zip(row,x))-a for row,a in zip(m,x))

checked = 0
for p in range(2, 29):
    q=p+1
    L=[F(p-1,p**3),F(q-1,q**3)]
    H=[l*(1-l) for l in L]
    a=F(p*p-1,p*p)
    gram=((1,0,a,0),(0,H[0],a*L[0],0),(a,a*L[0],1,0),(0,0,0,H[1]))
    G=p**6*q**6
    K=G**2
    V=q*(q+1)
    v=F(q-1,V)
    def dot(i,x):
        return sum(r*s for r,s in zip(gram[i],x))
    def update(r, eps, x):
        i=2*r
        l,h=L[r],H[r]
        A,B=dot(i,x),dot(i+1,x)
        out=list(x)
        out[i] += -8*h*A-eps*4*(1-2*l)*B
        out[i+1] += -8*B+eps*4*(1-2*l)*A
        # Independent restriction of the four primitive reflections to L_r.
        # D(w)=lambda*w-z, D(z)=-H*w+(1-lambda)*z.
        P=((1,0),(0,0))
        D=((l,-h),(-1,1-l))
        y=(A,B/h)
        # Positive chart direction is parent first in this convention.
        for m in ((P,D,P,D) if eps==1 else (D,P,D,P)):
            y=reflection(m,y)
        ref=list(x)
        ref[i] += y[0]-A
        ref[i+1] += y[1]-B/h
        assert tuple(out)==tuple(ref)
        return tuple(out)
    letters=tuple(product(range(2),(-1,1)))
    states=[(0,1,0,0)]
    for n in range(5):
        for x in states:
            u=-v*x[3]
            R=u*u*H[1]-v*v*H[0]
            D=G*V**2*K**(2*n)
            assert all(F(K**n*s).denominator==1 for s in x)
            assert (R*D).denominator==1 and R != 0
            assert R*R >= F(1,D*D)
            assert sum(x[i]*dot(i,x) for i in range(4))==H[0]
            checked+=1
        states=[update(r,e,x) for x in states for r,e in letters]
print(f'{checked} exact rational word-prefix checks; both directions; widths 2..28; lengths 0..4')
