from fractions import Fraction as Q
import itertools

checked = blind = 0
for P in range(3, 25):
    l = Q(1, P*P)
    g = l*(1-l)
    c = 1-2*l
    assert c*c+4*g == 1
    for s, a, b, env in itertools.product((-1,1), range(-4,5), range(-4,5), range(-3,4)):
        uu, vv, env_out = s*(c*a-2*g*b), s*(2*a+c*b), -s*env
        readings_in = (a, l*a+g*b+env, -env)
        readings_out = (uu, l*uu+g*vv+env_out, -env_out)
        def decode(t):
            base, i, j = t
            return base, i+j-l*base
        A, X = decode(readings_in)
        Al, Xl = decode(readings_out)
        assert (Al,Xl) == (s*(c*A-2*X), s*(2*g*A+c*X))
        assert g*Al*Al+Xl*Xl == g*A*A+X*X
        assert (Al, Xl/g) == (uu, vv)
        checked += 1
    for s in (-1,1):
        a,b = 0,1
        assert a == 0 and s*(c*a-2*g*b) != 0
        blind += 1
print(f'{checked} exact modal-ledger controls; {blind} base-only controls: PASS')
