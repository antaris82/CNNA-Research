from fractions import Fraction as F

n = 0
for p in range(2, 98):
    for q in (p+1, 2*p, 3*p, 8*p+1):
        for m in (q+1, q+7, 2*q, 7*q+1):
            rho = F(p-1, p)
            l = F((p-1)*(q-p), p*p*(q-1))
            mu = F(m-q, q*(m-1))
            ell = F(q-1, q)*mu
            const = rho/(q-1)
            assert rho*mu/p - ell*l == ell*const
            assert l*l*p*p == const*const*(q-p)**2
            assert F(p*(q-p), q-1)*(rho/p)**2 == rho*l
            a, b = 8*l*(1-l), 8*mu*(1-mu)
            S, Q = a+b-a*b*rho/2, a*b/p
            d = a+b*rho*l*(5-20*l+16*l*l)
            assert S > 0 and Q > 0 and S*S > 4*Q
            assert d*(S-d) > Q
            n += 1
print(f'{n} exact rational checks: adjacent overlaps, cancellation, visible fraction, separated roots and interior weight in the coordinate model.')
for p in range(2, 100):
    assert (F(p-1, p)-1)**2 + (p-1)*F(1,p)**2 == F(1,p)
    assert (F(p-1,p)-1)**2 + (p-1)*F(1,p)**2 + F(1,p) == F(2,p)
print('98 finite root-versus-tail compensation controls; no strong-limit proof is inferred.')
