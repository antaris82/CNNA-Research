from fractions import Fraction as Q
from itertools import product

def rotate(u, x):
    c = (1-u*u)/(1+u*u)
    s = 2*u/(1+u*u)
    return (c*x[0]-s*x[1],s*x[0]+c*x[1])

def power(u, x, k, reverse=False):
    for _ in range(k):
        x = rotate(u,x)
        if reverse:
            x = tuple(-y for y in x)
    return x

def maxdiff(x,y):
    return max(abs(a-b) for a,b in zip(x,y,strict=True))

def sqsum(x):
    return sum(a*a for a in x)

fixtures = 0
nonzero = 0
for q, extra, ai, bi in product(range(2,34),range(3),range(-2,3),range(-2,3)):
    m,l = q+extra,q+2*extra
    x = (Q(ai,3),Q(bi,4))
    moving = (x[0]+Q(1,l),x[1]-Q(1,l))
    s = sum(abs(k) for k in moving)
    upper = power(Q(1,q), moving,3)
    child = power(Q(1,m), moving,3,True)
    six = power(Q(1,m), moving,6,True)
    assert sqsum(upper)==sqsum(child)==sqsum(six)==sqsum(moving)
    er_u = 9*s/q + Q(1,l)
    er_c = 9*s/m + Q(1,l)
    er_s = 18*s/m + Q(1,l)
    assert maxdiff(upper,x)<=er_u
    assert maxdiff(child,tuple(-a for a in x))<=er_c
    assert maxdiff(six,x)<=er_s
    d3 = tuple((a-b)/2 for a,b in zip(upper,child,strict=True))
    d6 = tuple((a-b)/2 for a,b in zip(upper,six,strict=True))
    e3,e6 = (er_u+er_c)/2,(er_u+er_s)/2
    assert maxdiff(d3,x)<=e3
    assert sqsum(d6)<=2*e6*e6
    assert abs(sqsum(d3)-sqsum(x))<=sum(e3*(abs(d)+abs(a)) for d,a in zip(d3,x,strict=True))
    nonzero += sqsum(d6)>0
    fixtures += 1
assert nonzero>0
print(f"RATIONAL_CONTROL_PASS {fixtures} moving-input fixtures; {nonzero} six-step finite discrepancies nonzero despite convergent bound")
