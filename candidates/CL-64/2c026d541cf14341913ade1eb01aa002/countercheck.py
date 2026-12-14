from fractions import Fraction as Q


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b, r):
    return a[0]*b[0] - r*a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def power(z, n, r):
    a = (Q(1), Q(0))
    while n:
        if n & 1:
            a = mul(a, z, r)
        z = mul(z, z, r)
        n //= 2
    return a


def energy(z, r):
    return z[0]**2 + r*z[1]**2


def cayley(k, r):
    return (1-r*k*k)/(1+r*k*k), 2*k/(1+r*k*k)


def apply(k, r, x, p):
    s = r*k*k
    return ((1-s)*x+2*k*p)/(1+s), ((1-s)*p-2*k*r*x)/(1+s)


checks = [0, 0, 0, 0]
for q in range(2, 9):
    for d in range(6):
        r = (q-1)*q**d
        for n in range(-4, 5):
            for m in (1, 2, 3, 5):
                k = Q(n, m)
                s = k*k*r
                c = cayley(k, r)
                z = sub(cayley(2*k, r), power(c, 2, r))
                assert energy(z, r) == 16*s**3/((1+4*s)*(1+s)**2)
                assert energy(c, r) == 1
                checks[0] += 2
                for x, p in ((Q(0), Q(1)), (Q(1), Q(0)), (Q(-3, 7), Q(5, 11))):
                    v = apply(k, r, x, p)
                    assert r*v[0]**2+v[1]**2 == r*x*x+p*p
                    assert mul(c, (p, x), r) == (v[1], v[0])
                    checks[1] += 2
                for j in range(5):
                    a = power(cayley(k/(2*2**j), r), 2**j, r)
                    b = power(cayley(k/(2*2**(j+1)), r), 2**(j+1), r)
                    assert energy(sub(a, b), r) <= k**6*r**3/(16*4**j)**2
                    checks[2] += 1
    for k in (Q(1, 17), Q(-2, 9), Q(1), Q(5)):
        for exponent in (20, 40, 80):
            r = (q-1)*q**exponent
            s = k*k*r
            dsq = energy(sub(cayley(2*k, r), power(cayley(k,r),2,r)), r)
            assert dsq < 4 and 4-dsq < Q(10, 1)/s
            checks[3] += 1

print(f'{sum(checks)} exact checks (modal defects/isometries {checks[0]}; '
      f'native matrix intertwiners/energies {checks[1]}; dyadic certificates {checks[2]}; '
      f'sharp-tail bounds {checks[3]})')
