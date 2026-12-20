"""Exact rational check of the record bound and its sharpness on a native Gram model.

Uses the independently supplied finite joined-star control. The third-write
matrix is *not* extended to the full Gram carrier: only its established action
on the four prepared vectors is used here. Lean proves the unrestricted words.
"""
from fractions import Fraction as F
from itertools import product
import sys
from pathlib import Path

if len(sys.argv) == 2:
    source = Path(sys.argv[1])
else:
    source = Path(__file__).resolve().parents[1] / 'reactivation' / 'controls'
sys.path.insert(0, str(source))
from reactivation import apply, build, dot, lin  # noqa: E402


def require(cond, label):
    if not cond:
        raise ArithmeticError(label)


gram, eye, d1, e0, w0, w1, _ = build()
x, _, _, _, _, r, z, _ = eye
q = lin(2, apply(d1, apply(e0, x)), -1, apply(e0, x))


def pair(a, b):
    return dot(a, apply(gram, b))


require((pair(z, z), pair(r, r), pair(q, q)) == (F(1), F(1, 2), F(1, 4)), 'exact energies')
require(pair(r, q) == pair(z, r) == pair(z, q) == 0, 'orthogonal components')
preps = [lin(1, z, 1, lin(a, r, b, q)) for a, b in product((-1, 1), repeat=2)]
# Actual write on this prepared family: z -> -z, R -> R, Q -> Q.
seeds = preps + [lin(-1, z, 1, lin(a, r, b, q)) for a, b in product((-1, 1), repeat=2)]
front = set(seeds)
visited = set(front)
for _ in range(5):
    front = {apply(w, a) for w in (w0, w1) for a in front}
    visited |= front
for a in visited:
    require(pair(a, a) == F(7, 4), 'end state energy')
    require(abs(pair(z, a)) == 1, 'unsigned reference')
# Canonically align the sign of each endpoint using its reference.
aligned = {tuple(pair(z, a)*c for c in a) for a in visited}
minimum = min(pair(a, b) for a in aligned for b in aligned)
require(minimum == F(1, 4), 'sharp overlap lower bound')
require(pair(preps[0], preps[-1]) == F(1, 4), 'explicit sharp pair')
print(f'{len(visited)} distinct visited endpoints; {len(aligned)**2} aligned endpoint-pair checks; exact minimum overlap {minimum}')
