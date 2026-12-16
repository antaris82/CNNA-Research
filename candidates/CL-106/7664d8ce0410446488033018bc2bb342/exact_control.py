from fractions import Fraction as Q
from itertools import product
import sympy as s

def add(z, w):
    return z[0]+w[0], z[1]+w[1]

def neg(z):
    return -z[0], -z[1]

def mul(z, w):
    return z[0]*w[0]-z[1]*w[1], z[1]*w[0]+z[0]*w[1]

def cross(z, w):
    return mul(z, (w[0],-w[1]))

def norm(z):
    return z[0]**2+z[1]**2

q = [(Q(1),Q(0)), (Q(0),Q(1)), (Q(-1),Q(0)), (Q(0),Q(-1)),
     (Q(3,5),Q(4,5)), (Q(5,13),Q(-12,13))]
pts = [(Q(x,3),Q(y,2)) for x,y in product(range(-2,3),repeat=2)]
n = 0
for u,v,z,w in product(q,q,pts,pts[::4]):
    k = cross(z,w)
    assert cross(mul(u,z),mul(u,w)) == k
    assert norm(k) == norm(z)*norm(w)
    k2 = cross(mul(u,z),mul(v,w))
    assert 4*norm(z)*norm(w)-norm(add(k,k2)) == norm(z)*norm(w)*norm(add(u,neg(v)))
    n += 1
print(f"phase_norm_covariance_determinant={n}")

def S(z):
    return s.Rational(z[0]) + s.I*s.Rational(z[1])

n = 0
for g, length in product(range(1,5),range(1,6)):
    phases = list(map(S,q[:g]))
    # Add a second occupied coordinate in the first multiplier block.
    phases.append(phases[0])
    rows = s.Matrix([[s.expand(v**t) for v in phases] for t in range(length)])
    assert rows.rank() == min(g,length)
    n += 1
print(f"distinct_occupied_block_rank={n}")

for z in (s.Matrix([1,0,1,0]), s.Matrix([1,0,0,1])):
    jz = s.Matrix([-z[1], z[0], -z[3], z[2]])
    C = (z*z.T+jz*jz.T)/2
    assert C.rank() == 2
    assert C.extract([0,2],[0,2]).rank() == (1 if z[2] else 2)
print("real_quadrature_position_rank=2")
