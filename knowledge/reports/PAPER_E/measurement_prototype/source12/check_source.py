#!/usr/bin/env python3
"""Independent exact tests of the finite source coordinates, not a Hilbert-space proof."""
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so that all checks execute.")


@dataclass(frozen=True)
class F:
    """x + y sqrt(7)."""
    x: Q
    y: Q = 0

    def __add__(self, z):
        return F(self.x + z.x, self.y + z.y)

    def __neg__(self):
        return F(-self.x, -self.y)

    def __mul__(self, z):
        return F(self.x*z.x + 7*self.y*z.y, self.x*z.y + self.y*z.x)


def scale(t, v):
    return t*v[0], t*v[1]


def add(u, v):
    return u[0]+v[0], u[1]+v[1]


@lru_cache(None)
def energy(v):
    x, y = v
    return x*x + y*y


# Branch zero: ffGapAdjacent = 1/8, cl104A and cl104Beta from the two-tick rotor.
C, S = F(2*Q(1, 8)-1), F(0, Q(1, 4))
A, B = C*C + -(S*S), S*C + C*S
R = F(0, Q(-3, 7))  # initial bank multiplier, never used in tick()
assert (A, B) == (F(Q(1, 8)), F(0, Q(-3, 8)))
assert B*R == F(1)+A and A*A+B*B == F(1)
ZERO, q = (F(0), F(0)), (F(1), F(-1))
CHARGED = scale(R, q)


@lru_cache(None)
def rotate(v):
    x, y = v
    return C*x + -(S*y), S*x + C*y


def tick(bank, waiting, tape, adaptive):
    u, rest = waiting[0], waiting[1:]
    # K=1. Only the two endpoint responses of a fresh Ready cell are needed.
    dose = energy(u)*F(Q(1, 2))
    assert dose in (F(0), F(1))
    lamp = dose == F(1)
    if adaptive and not lamp:
        return bank, rest, [u]+tape, lamp
    x = rotate(add(scale(A, bank), scale(-B, u)))
    y = add(scale(B, bank), scale(A, u))
    return x, list(map(rotate, rest)), [y]+tape, lamp


# Independent reference via the characteristic recurrence, with a signed first turn.
turn = [q, (F(Q(-3, 4), Q(1, 4)), F(Q(3, 4), Q(1, 4)))]
while len(turn) <= 64:
    turn.append(add(scale(C+C, turn[-1]), scale(F(-1), turn[-2])))


def run(word, initial=CHARGED, adaptive=False):
    waiting = [scale(F(-1), q) if bit else ZERO for bit in word]
    tape, banks, phase = [], [initial], 0
    budget = energy(initial) + F(2*sum(word))
    for k, bit in enumerate(word):
        assert waiting[0] == (scale(F(-1), turn[phase]) if bit else ZERO)
        x, waiting, new, lamp = tick(banks[-1], waiting, tape, adaptive)
        assert lamp == bit and new[1:] == tape
        assert sum(map(energy, waiting + new), energy(x)) == budget
        if adaptive:
            assert new[0] == (turn[phase] if bit else ZERO)
            assert x == scale(R, turn[phase+bit])
        phase += bit if adaptive else 1
        tape, banks = new, banks + [x]
    return banks, tape[::-1]


def main():
    false_match = scale(F(0, Q(1, 3)), q)  # energy unchanged once, then drifts
    for x in (CHARGED, ZERO, q, (F(2), F(1)), false_match):
        banks, pulses = run([1]*64, x)
        e0, e1, e2 = map(energy, banks[:3])
        assert (e0 == e1 == e2) == (x == CHARGED)
        if x == false_match:
            assert e0 == e1 != e2
        error = energy(add(x, scale(-R, q)))
        for k, y in enumerate(pulses):
            assert energy(add(banks[k], scale(-R, turn[k]))) == error
            assert energy(add(y, scale(F(-1), turn[k]))) == B*B*error
            error = A*A*error

    for k in range(32):
        _, pulses = run([1]*k+[0, 1])
        assert pulses[:k] == turn[:k]
        assert pulses[k] == scale(F(1)+A, turn[k])
        assert pulses[k+1] == scale(A*A, turn[k+1])
        _, ended = run([1]*k+[0])
        assert ended == pulses[:-1]

    count = 0
    for n in range(8):
        for word in product((0, 1), repeat=n):
            _, pulses = run(word, adaptive=True)
            assert [v for v in pulses if v != ZERO] == turn[:sum(word)]
            count += 1
    run([1]*20 + [0]*24 + [1]*20, adaptive=True)
    print("PASS Q(sqrt(7)): 5 starts x 64 pulses (incl. cold and false match),",
          "32 gap/end positions,",
          count, "lamp-controlled words (all lengths 0..7) + 1 long pause, exact energy and tape checks.")


if __name__ == "__main__":
    main()
