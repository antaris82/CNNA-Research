"""Exact controls for the prepared binary rotor and the two stored rows.
This does not simulate the full Omega completion. Run with Python 3 and assertions enabled.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

c = Q(-3,4)
level = c**6 / 2
assert level == Q(729,8192)
print("Threshold", level, "head", 2*c*c, "tail", 2*c**6)
x,y = Q(1),Q(0)
coeff = []
for k in range(1024):
    assert x*x+7*y*y == 1
    assert (x*x-7*y*y)**2 + 7*(2*x*y)**2 == 1
    assert x*x != 7*y*y
    for sign in (-1,1):
        a,b = x,sign*y
        assert (a*a+7*b*b,2*a*b) == (1,sign*2*x*y)
        assert (a*a-7*b*b)**2 == 1-7*(2*a*b)**2
    coeff.append((2*x*y,k))
    x,y = (-3*x-7*y)/4,(x-3*y)/4
assert len({a for a,_ in coeff}) == len(coeff)
coeff.sort()
gap,i,j = min((b-a,i,j) for (a,i),(b,j) in zip(coeff,coeff[1:]))
print("Distinct binary sine coefficients", len(coeff))
print("Closest two k in [0,1023] for the first squared tap", i,j)
dsq = 7*(c*c*gap)**2
assert dsq > 0
for d in range(1,100):
    if dsq >= Q(1,10**(2*d)):
        assert dsq < Q(1,10**(2*(d-1)))
        print("Exact gap bracket [10^-%d,10^-%d)" % (d,d-1))
        break
else:
    raise AssertionError
def place(data):
    return {i for i in data if data[i] and data.get(i+1,0)}
ncase=0
for old,src in product(product((0,-1,1), repeat=5),(-1,0,1)):
    before=place(dict(enumerate(old)))
    after=place(dict(enumerate((src,)+old)))
    assert after=={j+1 for j in before}|({0} if src and old[0] else set())
    ncase+=1
print("Entrance configurations", ncase)
for n in range(80):
    a={n:-c,n+1:c**3}
    assert place(a)=={n}
    a={j+4:v for j,v in a.items()}
    a.update({0:-c,1:c**3})
    assert place(a)=={0,n+4}
    assert (a[0],a[1])==(a[n+4],a[n+5])
print("Identical delayed copies",80)
def test(a,b):
    return (c**3+a)**2+(-c**3+b)**2
bound=-c**3/2
assert 2*bound**2==level and test(bound,-bound)==level
count=0
for i,j in product(range(-64,65),repeat=2):
    a,b=bound*i/65,bound*j/65
    assert 2*a*a < level and 2*b*b < level
    assert a*a+b*b < level < test(a,b)
    count+=1
print("Independent subcritical error pairs at k=0",count)
print("Boundary equality misses the weak row")
