from fractions import Fraction as Q
# Use rational points on the same unit circle. Native coefficients are
# verified separately by the Lean identities.
checks = 0
for m in range(2, 26):
    t = Q(1, m)
    a, q = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    assert a*a+q*q == 1
    x, y = a, -q*q
    incoming = x*x+y*y
    for j in range(20):
        f = q*x
        L, R = a*f-q*y, q*f+a*y
        old = x*x+y*y
        x, y = a*x, Q(0)
        assert L*L+R*R+x*x == old
        if j==0:
            assert L==q and R==0
        else:
            assert L!=0 and R!=0
            assert R*R*(a*a)==L*L*(q*q)
        incoming-=L*L+R*R
        assert incoming==x*x
        assert sum(q*q*a**(2*i) for i in range(j+1))==1-a**(2*(j+1))
        checks+=1
# Exact scalar cancellation tests using the actual beta^2 formula and
# the survival mass 1-beta^2. No approximation to irrational beta needed.
for P in range(2,33):
    lam=Q(P-1,P**3)
    z=16*lam*(1-lam)*(1-2*lam)**2
    r=1-z
    assert 0<z<1
    for n in range(17):
        c=1-r**n
        assert c==sum(z*r**j for j in range(n))
        assert c<=n*z
        checks+=1
print(f'{checks} exact delay, phase-independent budget and cancellation-time checks PASS')
