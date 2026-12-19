"""Exact controls for GREEDY.md on independent expansion coefficients."""
from fractions import Fraction as R
from itertools import product


def norm(z):
    # Frame (sqrt(3) H, K, c, sqrt(3) t, c2, sqrt(3) t2).
    # The last pair models an orthogonal extra lower plane.
    h, k, u, v, r, s = z
    return 3*h*h + k*k + u*u + k*u + 3*v*v + r*r + 3*s*s


def diff(x, y):
    return tuple(a-b for a, b in zip(x, y))


def move(z, letter):
    h, k, u, v, r, s = z
    if letter == "F":
        b = k + u/2
        return (b-h)/2, k-3*(h+b)/2, u, v, r, s
    if letter == "G":
        c = u + k/2
        return h, k, u+3*(v-c)/2, -(c+v)/2, (3*s-r)/2, -(r+s)/2
    raise ValueError(letter)


def scores(z):
    return tuple(norm(diff(move(z, m), z))/3 for m in "FG")


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def step(z):
    p, q = scores(z)
    letter = "F" if p > q or (p == q and z[0]*z[3] < 0) else "G"
    next_z = move(z, letter)
    require(max(scores(next_z)) >= max(p, q), "monotonicity")
    return letter, next_z


def walk(z, word):
    history, values = [z], []
    for expected in word:
        values.append(scores(z))
        letter, z = step(z)
        require(letter == expected, "choice")
        history.append(z)
    return history, values


def at(a, b, c, d):
    # Input pairings (sqrt(3) a, b, c, sqrt(3) d).
    a, b, c, d = map(R, (a, b, c, d))
    return a, (4*b-2*c)/3, (4*c-2*b)/3, d, R(), R()


def check():
    count = 0
    for tup in product((-1, 0, 1), repeat=6):
        z = tuple(map(R, tup))
        h, k, u, v, r, s = z
        p, q = scores(z)
        require(p == 3*h*h + (k+u/2)**2, "upper score")
        require(q == (u+k/2)**2 + 3*v*v + r*r + 3*s*s, "lower score")
        for i, letter in enumerate("FG"):
            y = move(z, letter)
            require(norm(y) == norm(z), "Gram isometry")
            require(scores(y)[i] == (p, q)[i], "self score")
            require(move(move(y, letter), letter) == z, "order three")
        step(z)
        count += 1
    h, s = walk(at(4, 1, 7, 1), "GFFGGFFF")
    require(all(p != q for p, q in s) and h[5] == h[8], "strict lock")
    u = R(1, 2)
    h, s = walk(at(-u, u, u, u), "FGFFGG")
    require(h[0] == h[-1] and len(set(h)) == 6, "six-cycle")
    require(s == [(1, 1)]*3 + [(1, R(13, 16)), (1, 1), (R(13, 16), 1)],
            "tie scores")
    print(count, "exact frame inputs, strict lock and six-cycle verified")


def edge(j, m, l, steps, expected):
    rho = R(j-1, j)
    mu, nu = R(m-j, j*(m-1)), R(l-m, m*(l-1))
    u, v = mu*(1-mu), nu*(1-nu)
    p, q = 8*u, 8*v
    # Pairings divided by sqrt(A) and by (1,sqrt(u),rho sqrt(u),rho sqrt(uv)).
    a, b, c, d = map(R, (1, 0, 0, 0))
    switch = None
    cosine, previous = R(1), 1-p
    for n in range(steps):
        upper, lower = p*(a*a + u*b*b), q*rho*rho*u*(c*c + v*d*d)
        if switch is None:
            require(upper == p and a == cosine, "pre-handoff probe")
            require(lower == q*rho*rho*(1-cosine*cosine), "threshold")
        if lower > upper:
            if switch is None:
                switch = n
                saved = a, lower
            else:
                require(saved == (a, lower), "frozen probe and constant lower score")
            old = c
            # Two ordinary single rotations in rescaled coordinates.
            for _ in range(2):
                c, d = (2*nu-1)*c-2*v*d, 2*c+(2*nu-1)*d
            b += rho*rho*(c-old)
        else:
            require(switch is None, "no return")
            old = b
            for _ in range(2):
                a, b = (2*mu-1)*a-2*u*b, 2*a+(2*mu-1)*b
            c += b-old
            cosine, previous = 2*(1-p)*cosine-previous, cosine
    require(switch == expected, "first strict handoff")


def check_views():
    edge(2, 3, 9, 20, None)
    edge(4, 5, 11, 30, 14)
    for j, first in ((8, 3), (16, 4), (32, 7), (64, 14), (128, 26), (256, 51)):
        edge(j, j+1, j+2, first+16, None)
        edge(j, j+1, j+3, first+16, first)
    print("14 exact edge histories, including two refinement families")


if __name__ == "__main__":
    check()
    check_views()
