"""Finite rational checks by a direct, sign-independent two-coordinate recurrence."""
from fractions import Fraction as Q


def check(p):
    gap = Q(p - 1, p**3)
    a = 1 - 8 * gap * (1 - gap)
    d = 1 - a*a
    rate = a*a*d*d
    if rate <= 0:
        raise ValueError(p)
    # Represent y as beta*t and avoid square roots.
    x, t, total, prev = 1, 0, 0, 0
    for j in range(1, 65):
        x, t = a*x - d*t, x + a*t
        value = d*t*t
        if x*x + value != 1:
            raise ArithmeticError((p,j))
        total += max(0,value-prev)
        prev = value
        if j % 2 == 0 and total < (j//2)*rate:
            raise ArithmeticError((p,j))
        if p == 2 and j == 3:
            if total != Q(29295,16384):
                raise ArithmeticError(total)
            print("P=2, positive mass through three steps", total)
    print("P",p,"paired prefixes checked",32)


for arity in [2,3,4,5,8,16,31,64,127]:
    check(arity)
