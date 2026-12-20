"""Finite exact cross-check on a rational two-port model.

U,W are orthogonal unit bank coordinates. Port entries are stored in units
of beta. The two finite tapes wrap from the last outgoing to the last
incoming point. We use only the two bank starts and stop before a wrap.
The spectral formula uses the geometric continuation of the open-tape
moments. It is not the spectral density of the finite cyclic model.
No integration, Hilbert-space completion or positive physical time is
asserted by this test. Widths below five test coefficients only.
"""
from dataclasses import dataclass
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ArithmeticError("exact control failed")


@dataclass(frozen=True)
class C:
    x: Q
    y: Q = Q(0)

    def __add__(a, b):
        return C(a.x+b.x, a.y+b.y)

    def __neg__(a):
        return C(-a.x, -a.y)

    def __sub__(a, b):
        return a + (-b)

    def __mul__(a, b):
        return C(a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x)

    def bar(a):
        return C(a.x, -a.y)

    def reciprocal(a):
        d = a.x*a.x + a.y*a.y
        check(d > 0)
        return C(Q(a.x)/d, -Q(a.y)/d)


zero, one, i = C(Q(0)), C(Q(1)), C(Q(0), Q(1))
I = (one, zero, zero, one)
O = (zero,)*4
half = C(Q(1, 2))
P = (half, i*half, -i*half, half)
M = (half, -i*half, i*half, half)


def real(a, b, c, d):
    return tuple(C(Q(x)) for x in (a, b, c, d))


def add(A, B):
    return tuple(a+b for a, b in zip(A, B, strict=True))


def scale(a, A):
    return tuple(a*x for x in A)


def mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def star(A):
    a, b, c, d = A
    return (a.bar(), c.bar(), b.bar(), d.bar())


def det(A):
    a, b, c, d = A
    return a*d-b*c


def inverse(A):
    a, b, c, d = A
    H = scale(det(A).reciprocal(), (d, -b, -c, a))
    check(mul(H, A) == I == mul(A, H))
    return H


def unit(t):
    return C((1-t*t)/(1+t*t), 2*t/(1+t*t))


def rotation(u):
    return real(u.x, -u.y, u.y, u.x)


def commutes(A, B):
    return mul(A, B) == mul(B, A)


N = 9
widths = (2, 3, 4, 5, 7, 11, 17, 31, 101)
upper = tuple(unit(t) for t in (Q(1, 4), Q(1, 2), Q(1), Q(3, 2), Q(4)))
phases = (one, -one) + upper + tuple(z.bar() for z in upper)
turns = (one, -one, i, -i, unit(Q(2, 3)))
check(len(set(phases)) == len(phases))
check(all(z*z.bar() == one for z in phases+turns))
check(all(z.y > 0 for z in upper))
check(add(P, M) == I and mul(P, M) == mul(M, P) == O)
for u in turns:
    R = rotation(u)
    for projector, character in ((P, u), (M, u.bar())):
        check(star(projector) == mul(projector, projector) == projector)
        check(mul(R, projector) == scale(character, projector))
        check(commutes(R, projector))


def seed(first, second):
    return (Q(first), Q(second), (Q(0),)*(2*N+1), (Q(0),)*(2*N+1))


def evolve(state, back):
    # Tape indices 0,1,...,N,-N,...,-1. For the inverse undo J and L,
    # then unshift and undo each contact in reverse order.
    u, w, left, right = state
    x, y = list(left), list(right)
    if back:
        if flip:
            u, w = c*u + s*w, s*u - c*w
        v = w + a*x[1] - y[1]
        w, x[1], y[1] = w-beta2*v, x[1]-a*v, y[1]+v
        for tape in (y, x):
            tape.append(tape.pop(0))
            u, tape[0] = a*u + beta2*tape[0], a*tape[0] - u
    else:
        for tape in (x, y):
            u, tape[0] = a*u - beta2*tape[0], u + a*tape[0]
            tape.insert(0, tape.pop())
        v = w + a*x[1] - y[1]
        w, x[1], y[1] = w-beta2*v, x[1]-a*v, y[1]+v
        if flip:
            v = ((1-a)*u - (1+a)*w)/(1+r)
            u, w = u-(1-a)*v, w+(1+a)*v
    return (u, w, tuple(x), tuple(y))


def gram(A, B):
    return A[0]*B[0] + A[1]*B[1] + beta2*sum(
        x*y for j in (2, 3) for x, y in zip(A[j], B[j], strict=True))


def block(A, B):
    return real(*(gram(x, y) for x in A for y in B))


def orbit(back):
    frames = [(seed(1, 0), seed(0, 1))]
    for n in range(1, N+1):
        next_frame = tuple(evolve(v, back) for v in frames[-1])
        for before, after in zip(frames[-1], next_frame, strict=True):
            check(evolve(after, not back) == before)
            for tape in after[2:]:
                # Inverse propagation occupies 0,-1,...,-(n-1).
                # Forward propagation occupies 1,...,n.
                if back:
                    check(not any(tape[1:len(tape)+1-n]))
                else:
                    check(tape[0] == 0 and not any(tape[n+1:]))
        frames.append(next_frame)
    return frames


blocks = phases_seen = prefixes = rotations = positive = exceptional = 0
for width in widths:
    gap = Q(width-1, width**3)
    a = 1 - 8*gap*(1-gap)
    beta2 = 16*gap*(1-gap)*(1-2*gap)**2
    r = a*a
    c, s = 2*a/(1+r), beta2/(1+r)
    check(0 < r < 1 and r + beta2 == 1 and c*c + s*s == 1)
    for flip in (False, True):
        J = real(c, s, s, -c) if flip else I
        check(star(J) == J and mul(J, J) == I)
        future, past = orbit(False), orbit(True)
        pos = [block(future[0], f) for f in future]
        neg = [block(past[0], f) for f in past]
        for n in range(N+1):
            check(pos[n] == neg[n] == scale(C(r**n), J if n % 2 else I))
            for m in range(N+1):
                for frames in (future, past):
                    check(block(frames[m], frames[n]) == pos[abs(m-n)])
                    blocks += 1
        # The output columns are beta times [[1,-a],[a,1]] at age one.
        emit = real(*(v[k][1] for k in (2, 3) for v in future[1]))
        check(emit == real(1, -a, a, 1))
        check(scale(C(beta2), mul(star(emit), emit)) == scale(C(1-r*r), I))
        for z in phases:
            phases_seen += 1
            X = scale(C(r)*z, J)
            H = inverse(add(I, scale(-one, X)))
            S = scale(C(1-r*r), mul(H, star(H)))
            check(S == star(S) and all(t.y == 0 for t in S))
            check(S[0].x > 0 and S[3].x > 0 and det(S).x > 0)
            check(S == scale(C(beta2), mul(star(mul(emit, H)), mul(emit, H))))
            # Positive and negative lags are taken from separate simulations.
            partial, zn, power = I, one, I
            for n in range(N+1):
                if n:
                    zn, power = zn*z, mul(power, X)
                    partial = add(partial, add(scale(zn, pos[n]), scale(zn.bar(), neg[n])))
                tail = mul(mul(power, X), H)
                check(add(partial, add(tail, star(tail))) == S)
                prefixes += 1
            for sign in (1, -1):
                axis = real(1 + sign*c, 0, sign*s, 0)
                rate = sign*r if flip else r
                density = (1-r*r)/(1-2*rate*z.x+r*r)
                check(density > 0 and mul(S, axis) == scale(C(density), axis))
                check(mul(H, axis) == scale((one-C(rate)*z).reciprocal(), axis))
            for R in map(rotation, turns):
                check(commutes(S, R) == (not flip or z.x == 0 or R[1] == zero))
                check(commutes(H, R) == (not flip or R[1] == zero))
                rotations += 1
            for A, B in ((P, M), (M, P)):
                check((mul(A, mul(S, B)) == O) == (not flip or z.x == 0))
                check((mul(A, mul(H, B)) == O) == (not flip))
                # Both circular projections have nonzero weight even when
                # the frequency is on just one open semicircle.
                check(mul(A, mul(S, A)) == scale(half*(S[0]+S[3]), A) != O)
            if z.y > 0:
                positive += 1
                exceptional += int(flip and z.x == 0)
            reverse = inverse(add(I, scale(-one, star(X))))
            check(reverse == star(H))
            check(scale(C(1-r*r), mul(reverse, star(reverse))) == S)

print(f"PASS {len(widths)} widths, 2 laws, {N} lags each way, {blocks} Gram blocks.")
print(f"PASS {phases_seen} phase cases, {prefixes} bilateral sums with tails, "
      f"{rotations} commutation tests per matrix (H, S).")
print(f"PASS {positive} upper-half cases with both circular weights positive, "
      f"{exceptional} isotropic flip cases there (Re z = 0).")
