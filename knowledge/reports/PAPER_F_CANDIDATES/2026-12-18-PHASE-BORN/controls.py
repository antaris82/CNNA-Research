from cmath import exp
from fractions import Fraction as Q
from math import asin, expm1, log1p, sqrt


def check_variable_grid():
    total = 0
    for q in range(1, 21):
        for j in range(q):
            left = Q(2*j+1, 2*q)
            right = 1-left
            inputs = list(range(q+1)) + list(range(q, -1, -1))
            for m in inputs:
                a = left+Q(m, q)
                b = right+1-Q(m, q)
                n, k = a//1, b//1
                assert (n, k) in {(1, 0), (0, 1)}
                left, right = a-n, b-k
                assert 0 < left < 1 and left+right == 1
                assert (2*q*left).denominator == 1 and int(2*q*left) % 2 == 1
                total += 1
    print(f"variable native-grid arithmetic: {total} steps")


def sign(x):
    return (x > 0) - (x < 0)


def quadratic_sign(a, b):
    if not a or not b or sign(a) == sign(b):
        return sign(a) or sign(b)
    return sign(a)*sign(a*a-7*b*b)


def compare(k, acc, den, seed_quarters, threshold):
    return quadratic_sign((seed_quarters+2*k-4*threshold)*den, 4*acc)


def floor_total(k, acc, den, seed_quarters):
    lower, upper = 0, k+1
    while lower+1 < upper:
        middle = (lower+upper)//2
        if compare(k, acc, den, seed_quarters, middle) >= 0:
            lower = middle
        else:
            upper = middle
    return lower


def check_binary_phase(n):
    for seed in (1, 3):
        x, y, den = 1, 0, 1
        acc = left = right = 0
        for k in range(1, n+1):
            assert x*x+7*y*y == den
            assert x*x != 7*y*y
            acc = 16*acc+x*y
            l = floor_total(k, acc, den, seed)
            r = floor_total(k, -acc, den, 4-seed)
            assert compare(k, acc, den, seed, l) > 0
            assert (l-left, r-right) in {(1, 0), (0, 1)}
            assert l+r == k
            left, right = l, r
            x, y, den = -3*x-7*y, x-3*y, 16*den
        print(f"binary seed {seed}/4, {n} steps: {left} left, {right} right")
    assert floor_total(1, 0, 1, 2) == 1
    print("negative control: seed 1/2 gives (1,1) at the initial weight")


def check_quadratic_energy():
    for i in range(-10, 11):
        for j in range(-10, 11):
            x, y = Q(i, 7), Q(j, 7)
            left, right = (x+y)**2/2, (x-y)**2/2
            total = x*x+y*y
            assert left+right == total
            assert left == total/2+x*y and right == total/2-x*y
    print("CL-109 quadratic energy and Pythagoras: 441 exact chart inputs")

    w = (1, 0, 0)
    x = (Q(4, 5), Q(-3, 5), 0)
    old_bin = (0, 0, 1)
    post = (0, x[1], x[0])

    def pair(a, b):
        return sum(i*j for i, j in zip(a, b, strict=True))

    assert pair(post, post) == pair(x, x)
    for v in (w, (0, 1, 0), (Q(3, 5), Q(4, 5), 0), old_bin):
        after = pair(v, x)-pair(w, x)*pair(v, w)+pair(w, x)*pair(v, old_bin)
        assert pair(v, post) == after
    assert pair(w, post) == 0
    assert pair((0, 1, 0), post) == x[1]
    v = (Q(3, 5), Q(4, 5), 0)
    assert pair(v, x) == 0 and pair(v, post)**2 == Q(144, 625)
    print("sibling writer control: matched mode dark, orthogonal read preserved, interference removal can brighten")


def check_outlet_energy():
    for p in (2, 4, 17, 64):
        lam = Q(p-1, p**3)
        a = 1-8*lam*(1-lam)
        retention = a*a
        survival = Q(1)
        emitted = Q(0)
        increments = []
        for n in range(12):
            increment = (1-retention)*survival
            increments.append(increment)
            emitted += increment
            survival *= retention
            assert increment > 0 and survival == retention**(n+1)
            assert emitted+survival == 1
        beta_sq = 16*lam*(1-lam)*(1-2*lam)**2
        rotating_second_read = 2*a*a-1
        assert beta_sq > 0 and rotating_second_read+beta_sq == retention
        if p == 2:
            assert increments[:2] == [Q(63, 64), Q(63, 4096)]
            assert retention**2 == Q(1, 4096)
    print("CL-104 shell energies, source balance and second-read gap: 48 exact steps")


def check_moment():
    last_error = 1.0
    for p in (64, 256, 1024, 4096):
        lam = (p-1)/p**3
        log_s = 2*log1p(-8*lam*(1-lam))
        delta = 4*(asin(1/p)-asin(sqrt(1-2/p)/p))
        m2 = -expm1(log_s)/(1-exp(log_s+2j*delta))
        mean = (1+m2.imag)/2
        error = abs(mean-0.7)
        assert error < last_error and error < 1/p
        last_error = error
        print(f"conditional outlet moment, P={p}: left mean {mean:.9f}")


if __name__ == "__main__":
    check_variable_grid()
    check_binary_phase(2048)
    check_quadratic_energy()
    check_outlet_energy()
    check_moment()
