"""Exact independent reduced-coordinate check of the binary contact model.

Python 3 standard library only. Algebraic field elements are a+b*sqrt(3).
The stream's common real amplitude is carried via its square. At either
detector the residual Ready coefficient is real. Only squared coefficients
are needed for the orthogonal record ages. No threshold decision uses floats.
"""
from dataclasses import dataclass
from fractions import Fraction as Q


@dataclass(frozen=True)
class Scalar:
    a: Q
    b: Q = Q(0)

    def __add__(self, other):
        return Scalar(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        return Scalar(self.a - other.a, self.b - other.b)

    def __mul__(self, other):
        return Scalar(self.a * other.a + 3 * self.b * other.b,
                      self.b * other.a + self.a * other.b)

    def sign(self):
        if self.a * self.b >= 0:
            s = self.a + self.b
        else:
            s = self.a * (self.a * self.a - 3 * self.b * self.b)
        return int(s > 0) - int(s < 0)

    def clipped(self):
        if self.sign() <= 0:
            return ZERO
        if (self - ONE).sign() >= 0:
            return ONE
        return self

    def label(self):
        return str(self.a) if not self.b else f"{self.a} + ({self.b})*sqrt(3)"


ZERO, ONE, HALF = Scalar(Q(0)), Scalar(Q(1)), Scalar(Q(1, 2))
SURVIVAL = Scalar(Q(1, 64))
BEAT = (ZERO - HALF, Scalar(Q(0), Q(1, 2)))
NO_BEAT = (ONE, ZERO)


def steps(turn=BEAT, gain=512, onset=HALF, length=8):
    x, y = ONE, ZERO
    remaining = ONE
    score = [ZERO, ZERO]
    residual = [ONE, ONE]
    records = [[], []]
    trace = []
    for tick in range(1, length + 1):
        fresh = []
        for i in range(2):
            chi = (Scalar(Q(gain)) * (score[i] - onset)).clipped()
            # Reflection normal (sqrt(chi), -sqrt(2-chi)) in Ready, Armed.
            fresh.append(residual[i] * chi * (ONE + ONE - chi))
            residual[i] = residual[i] * (ONE - chi) * (ONE - chi)
            records[i].insert(0, fresh[i])
            assert sum(records[i], residual[i]) == ONE
        trace.append((tuple(score), tuple(fresh), tuple(ONE - r for r in residual)))
        mass = remaining * (ONE - SURVIVAL)
        for i, t in enumerate((x + y, x - y)):
            score[i] = score[i] + mass * t * t * HALF
        remaining = remaining * SURVIVAL
        x, y = turn[0] * x - turn[1] * y, turn[0] * y + turn[1] * x
        assert x * x + y * y == ONE
        assert score[0] + score[1] + remaining == ONE
    return trace


if __name__ == "__main__":
    run = steps()
    for i, (scores, fresh, lamps) in enumerate(run, 1):
        assert fresh == (ZERO, ONE if i == 3 else ZERO)
        assert lamps == (ZERO, ONE if i >= 3 else ZERO)
    assert run[1][0] == (Scalar(Q(63, 128)),) * 2
    assert run[2][0][1] == Scalar(Q(4095, 8192), Q(63, 16384))
    for j in range(3):
        print(f"tick {j+1}, score entering the gate",
              [q.label() for q in run[j][0]])
    print("first eight fresh L/R pairs",
          [tuple(x.label() for x in row[1]) for row in run])
    assert all(row[2] == (ZERO, ZERO) for row in steps(turn=NO_BEAT))
    assert steps(onset=Scalar(Q(1, 4)))[1][1] == (ONE, ONE)
    partial = steps(gain=10)
    r = partial[2][2][1]
    assert r.sign() > 0 and (ONE - r).sign() > 0
    assert partial[3][1][1].sign() > 0
    print("controls passed: no beat -> dark, low onset -> double,"
          " gain 10 -> partial transfer over multiple ages")
