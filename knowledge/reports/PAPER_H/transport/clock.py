"""Independent exact tests for the fixed edge in the basis (x, Dx, EDx)."""
from fractions import Fraction as F
from math import isqrt


def root(z):
    r = F(isqrt(z.numerator), isqrt(z.denominator))
    if r*r != z:
        raise ArithmeticError("not a rational square")
    return r


def check(q, m):
    rho, sigma = F(q-1, q), F(m-1, m)
    mu = F(m-q, q*(m-1))
    w = rho*rho
    gram = ((F(1), w, 0), (w, w, mu*w), (0, mu*w, mu*w))

    def pair(x, y):
        return sum(x[i]*gram[i][j]*y[j] for i in range(3) for j in range(3))

    def turn(z):
        a,b,c = z
        a,b,c = -a,-b,2*b+c
        return -a,2*a+b+2*mu*c,-c

    x = F(1), F(0), F(0)
    z = x
    values = []
    for _ in range(17):
        if pair(z, z) != 1:
            raise ArithmeticError("energy")
        values.append(pair(x, z))
        z = turn(turn(z))
    u, v = values[1:3]
    c = (1-v)/(2*(1-u))-1
    weight = (1-u)/(1-c)
    gain = (1-root((1+c)/2))/2
    parent = root(weight*(1-gain))
    child = weight/parent
    if (parent, child, gain, weight) != (rho, sigma, mu, rho*sigma):
        raise ArithmeticError("calibration")
    if 2*(1-u) != 16*weight*gain*(1-gain):
        raise ArithmeticError("chord")
    for a,b,d in zip(values, values[1:], values[2:]):
        if d != 2*c*b-a+2*(1-c)*(1-weight):
            raise ArithmeticError("recurrence")
    return values


if __name__ == "__main__":
    pairs = [(q,m) for q in range(2,24) for m in range(q+1,25)]
    for q,m in pairs:
        reads = check(q,m)
        if (q,m) in ((2,3),(3,9),(10,11)):
            print(q, m, "first three reads", *(str(x) for x in reads[:3]))
    print(len(pairs), "arity pairs,", 17*len(pairs), "energy checks,",
          15*len(pairs), "recurrence checks")
