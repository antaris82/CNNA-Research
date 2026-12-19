from fractions import Fraction as F
from math import isqrt


def square_chord(p):
    z=F(p-1,p**3)
    return 16*z*(1-z)


def count(t,D):
    r=t*t/D
    return isqrt(r.numerator//r.denominator)


checks=0
for p in range(2,31):
    D=square_chord(p)
    for d in (F(1,7),F(1),F(6),F(88,125)):
        for k in range(8):
            g=d*d-k*k*D
            if g==0:
                for n in range(1,101):
                    assert count(n*d,D)==n*k
                    checks+=1
                continue
            for B in (0,1,7,30):
                # If slope is faster use round nk+B+1; if slower test nk-B.
                n=1
                while abs(count(n*d,D)-n*k)<=B:
                    n *= 2
                    assert n<=2**25
                assert (count(n*d,D)>n*k+B) == (g>0)
                checks+=1
assert square_chord(5)==F(88,125)**2
D=square_chord(5)
assert all(count(F(88*n+z),D)==125*n+count(F(z),D)
           for n in range(101) for z in range(5))
print(f'PASS {checks} exact cadence checks and 505 shifted arity-five positive controls.')
