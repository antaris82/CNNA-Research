"""Exact controls for MutualReadDraft via the earlier two-star Gram model."""
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "reactivation" / "controls"))
from reactivation import apply, blend, build, dot, lin, mul, require


def main():
    gram, eye, _, _, upper, lower, mean = build()
    _, shared, sibling, _, _, packet, z, _ = eye
    residual = lin(1, shared, -1, sibling)
    t = mul(upper, mul(upper, upper))
    s = mul(lower, mul(lower, lower))
    contrast = blend(F(1, 2), t, -F(1, 2), s)

    def energy(x):
        return dot(x, apply(gram, x))

    def preview(turn, x):
        return apply(mean, apply(turn, x))

    def probe(w):
        return lin(energy(w), z, 1, w)

    def read(w, turn, x):
        return dot(probe(w), apply(gram, preview(turn, x)))**2

    u = preview(upper, packet)
    v = preview(lower, residual)
    require(min(energy(u), energy(v)) > 0, "test vectors")

    def state(a, b):
        return lin(1, z, 1, lin(2*a-1, packet, 2*b-1, residual))

    def act(x, c, d, order):
        j = (read(u, upper, x) > 0) != c
        l = (read(v, lower, x) > 0) != d
        if order == "reverse":
            if l:
                x = apply(s, x)
            j = (read(u, upper, x) > 0) != c
            return apply(t, x) if j else x
        if j:
            x = apply(t, x)
        if order == "forward":
            l = (read(v, lower, x) > 0) != d
        return apply(s, x) if l else x

    for a, b, c, d in product((False, True), repeat=4):
        x = state(a, b)
        require(energy(x) == F(7, 4) and apply(mean, x) == z, "equal summary")
        require(energy(apply(contrast, x)) == F(3, 4), "equal cost")
        require(read(u, upper, x) == a*(2*energy(u))**2, "upper read")
        require(read(v, lower, x) == b*(2*energy(v))**2, "lower read")
        y = act(x, c, d, "parallel")
        require(act(y, c, d, "parallel") == state(c, d), "two rounds")
        w = act(x, c, d, "forward")
        r = act(w, c, d, "forward")
        require((w == x) == ((a, b) == (c, d)), "unique rest")
        require(r == act(x, c, d, "reverse"), "reverse order")
        require(act(r, c, d, "forward") == x, "three sweeps")
    def overlap(x, y):
        return abs(dot(x, apply(gram, y))) * F(4, 7)

    require([energy(w) for w in (z, packet, residual)] == [1, F(1,2), F(1,4)], "frame norms")
    require(all(dot(w,apply(gram,v))==0 for w,v in ((z,packet),(z,residual),(packet,residual))), "orthogonality")
    for c, d in product((False, True), repeat=2):
        for a,b,i,j in product((False, True),repeat=4):
            expected = {(0,0): 7, (0,1): 5, (1,0): 3, (1,1): 1}[a != i,b != j]
            require(overlap(state(a,b),state(i,j)) == F(expected,7), "input Gram")
        for mode, second, result in [("parallel", (0,1), 1), ("forward", (0,1), 1), ("reverse", (1,0), 1)]:
            x,y = state(0,0),state(*second)
            observed=overlap(act(x,c,d,mode),act(y,c,d,mode))
            require(observed==F(result,7), mode)
            print(c,d,mode,second,overlap(x,y),observed)
    print(f"E(u) = {energy(u)}, E(v) = {energy(v)}")
    print("16 exact cases across four preparations and four controller polarities")


if __name__ == "__main__":
    main()
