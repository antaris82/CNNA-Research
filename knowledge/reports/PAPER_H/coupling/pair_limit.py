"""Finite controls for PAIR_LIMIT.md. Python 3 standard library only."""
import sys
from pathlib import Path
from fractions import Fraction as F
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")

folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'passages'
sys.path.insert(0, str(folder))
sys.dont_write_bytecode = True
from grid import N, dot, turn, unit


def checks():
    rng = Random(213)
    entries = words = nonzero = 0
    for q in range(3, N - 1):
        ids = [(s, i) for s in (0, 1) for i in range(q)]
        letters = [(s, p, m) for s in range(2) for p in range(q, N + 1) for m in range(p, N + 1)]
        for trial in range(8):
            if trial < 4:
                r, s, t = [(2, 4, 2), (0, 2, 4), (4, 2, 0), (2, 2, 2)][trial]
                W, V = (0, q, q + 1), (1, q + 1, q + 2)
                word = [W] * r + [V] + [W] * s + [V] * t
            else:
                word = [(0, q, q + 1), (1, q + 1, q + 2)]
                word += [rng.choice(letters) for _ in range(11)]
            output = {}
            for e in ids:
                y = unit(*e)
                for letter in word:
                    y = turn(*letter)(y)
                output[e] = y
            values = {}
            for e in ids:
                for f in ids:
                    assert dot(output[e], output[f]) == int(e == f)
                    a = dot(output[e], unit(*f))
                    if e != f:
                        # Sizes of the larger of the two one-edge stabilizer orbits.
                        size = (q - 1 if e[0] == 1 else q) if f[0] == 1 else (
                            q if e[0] == 1 else q - 2 + int(e[1] == 0 or f[1] == 0))
                        assert a * a * size <= 1
                        nonzero += int(bool(a))
                    key = (kind(e), kind(f), e == f)
                    assert values.setdefault(key, a) == a
                    entries += 1
            words += 1
    assert nonzero
    print(f'PASS {words} words, {entries} exact pair checks, {nonzero} nonzero off-diagonals')


def kind(e):
    return 2 if e[0] else int(e[1] != 0)


if __name__ == '__main__':
    checks()
