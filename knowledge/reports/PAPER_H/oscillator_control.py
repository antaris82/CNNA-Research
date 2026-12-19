from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")


def value(deg, point):
    return point**deg

def bracket_order(m, n, k, l, u, h, power):
    return sum(Q(comb(m, i)*comb(n, j)) * u**(m+n-power) * (-l*h/2)**i * (k*h/2)**j
               for i in range(m+1) for j in range(n+1) if i+j == power)

tests=0
for h_inv in (8, 15, 30):
    h = Q(1, h_inv)
    for k in range(-2,3):
        for l in range(-2,3):
            j = 2*h_inv
            u = h * (j-Q(k+l, 2))
            for m in range(4):
                for n in range(4):
                    fg = value(n,h*(j-Q(l,2))) * value(m,h*(j-l-Q(k,2)))
                    gf = value(m,h*(j-Q(k,2))) * value(n,h*(j-k-Q(l,2)))
                    first = h * (k*n-l*m) * u**(m+n-1)
                    assert fg-gf == first + 2 * sum(bracket_order(m,n,k,l,u,h,s) for s in (3,5))
                    tests+=1
print(tests, "exact midpoint checks on interior polynomial bands. No global limit or continuity test.")
