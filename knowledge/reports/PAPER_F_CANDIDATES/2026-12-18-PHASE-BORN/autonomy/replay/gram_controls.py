"""Finite exact comparison using rational pairs r+s*q for q^2=1-a^2."""
from fractions import Fraction as Q

def test_chart(P):
    value = Q(P-1, P**3)
    a = 1 - 8*value*(1-value)
    delta = 1 - a*a
    if not (0 < a < 1 and delta > 0):
        raise AssertionError(P)

    def add(x, y):
        return x[0]+y[0], x[1]+y[1]

    def neg(x):
        return -x[0], -x[1]

    def prod(x, y):
        return x[0]*y[0]+delta*x[1]*y[1], x[0]*y[1]+x[1]*y[0]

    z, u, v, h = (Q(0), Q(0)), (Q(1), Q(0)), (Q(0), Q(1)), (a, Q(0))

    def mix(x, y):
        return add(prod(h, x), neg(prod(v, y))), add(prod(v, x), prod(h, y))

    # W1 advances to W0, then to the contact slot. Only the third
    # forward interaction can write to the bank and youngest outgoing mode.
    bank = z
    for incoming in (z, z, u):
        bank, fresh = mix(bank, incoming)
    before = bank
    # Close the first route by feeding that mode back, then interact
    # with a blank second slot. HU has only bank and first fresh support.
    mid, first = mix(bank, fresh)
    after_bank, _ = mix(mid, z)
    hu, hv = mix(u, z)
    after = add(prod(hu, after_bank), prod(hv, first))
    defect = add(after, neg(before))
    if before != neg(v) or defect != (Q(0), 2*a*a*(1-a)) or defect == z:
        raise AssertionError((P, before, after, defect))

if __name__ == "__main__":
    for P in range(2, 130):
        test_chart(P)
    print("PASS 128 exact arities P=2..129, same-carrier Gram defect")
