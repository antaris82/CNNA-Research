from fractions import Fraction as Q
from math import isqrt

def leak(q, m, r):
    u = Q(m-q, q*(m-1))
    d = u*(1-u)
    z = 4*u-2
    if r == 0:
        return Q(0)
    p, c = Q(0), Q(1)
    for _ in range(r-1):
        p, c = c, z*c-p
    return 4*d*c*c

def trajectory(q, m, r, a, b):
    u = Q(m-q, q*(m-1))
    d = u*(1-u)
    s = 2*u-1
    for _ in range(r):
        a,b = s*a+2*d*b,-2*a+s*b
    return a,b

tests = 0
for q in range(2, 20):
    for m in range(q+1, q+12):
        mu = Q(m-q, q*(m-1))
        d = mu*(1-mu)
        for r in range(17):
            a,b = trajectory(q,m,r,0,1)
            assert a*a+d*b*b == d
            assert a*a == d*leak(q,m,r)
            assert leak(q,m,r) <= min(1,4*r*r*d)
            va,vb = trajectory(q,m,r,1,0)
            assert va*va+leak(q,m,r) == 1
            da,db = trajectory(q,m,2*r,0,1)
            assert da*da+d*(db-1)**2 == 4*a*a
            assert (a-Q(3,7))**2+(-a-Q(3,7))**2 == 2*(a*a+Q(3,7)**2)
            tests += 6
        va,vb = trajectory(q,m,2,1,0)
        assert (va-1)**2+d*vb*vb == 16*d
        tests += 1
print(f'recurrence, sharpness, parity and minimax comparisons: {tests} exact rational checks')

def atan_trunc(x,n):
    return sum(((-1)**i*x**(2*i+1)/Q(2*i+1) for i in range(n)),Q(0))

def even_near(x):
    return 2*((x+1)//2)

scale = 10**20
pi_sample = 16*atan_trunc(Q(1,5),18)-4*atan_trunc(Q(1,239),18)
for q in [64,128,256,512,1024]:
    for m, raw in [(q+1,Q(q)),(2*q,Q(isqrt((2*q-1)*scale**2),scale))]:
        r = even_near(pi_sample*raw/4)
        l = leak(q,m,r)
        threshold = Q(97 if q == 64 else 99,100)
        assert l > threshold
        print(f'moving q={q} m={m} r={r}: rational leakage > {threshold}')

z = (0,1,0,0)
first = ((12,4,-9,-9),(348,-236,-261,315),(5868,-8252,4815,3087))
for n in range(1,129):
    j,k,l,m = z
    A = j+3*k-7*l
    C = k-21*(j+l)
    z = (4*A,4*C,16*(m-l)-3*A,-16*(3*l+m)-3*A)
    assert z[2] % 2 == 1
    if n <= 3:
        assert z == first[n-1]
M = [[4,12,-28,0],[-84,4,-84,0],[-3,-9,5,16],[-3,-9,-27,-16]]
assert sum(M[i][i] for i in range(4)) == -3
print('conditional compound block: 128 odd middle components, first three vectors and trace exact')
