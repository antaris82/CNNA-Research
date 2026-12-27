from collections import Counter
from fractions import Fraction as Q
from itertools import product

counts = Counter()

def check(test, name):
    if not test:
        raise ArithmeticError(name)
    counts[name] += 1

for q in range(2,10):
    rho = Q(1,q)
    b = q-1
    for v in product(range(-2,3), repeat=min(q,4)):
        x = tuple(map(Q,v)) + (Q(0),)*(q-len(v))
        mean = sum(x)*rho
        loss = sum(a*a for a in x) - rho * sum(x)**2
        check(loss == sum((a-mean)**2 for a in x), 'current_variance')
        check((loss == 0) == (min(x) == max(x)), 'unique_minimum')
        for p in (Q(-3), Q(0), Q(4)):
            check((p-mean)**2 <= rho*sum((p-a)**2 for a in x), 'parent_error')
    for d in range(10):
        for r in (Q(0),rho/3,9*rho/10,99*rho/100,rho):
            a = q*r
            check(0 <= rho**d-r**d <= d*(rho-r), 'radial_control')
            for n in range(12):
                z = sum(b*q**j*r**j for j in range(n))
                num = sum(j*b*q**j*r**j for j in range(n))
                check((1-a)*num+b*n*a**n == a*z, 'number_remainder')
                if a == 1:
                    check(2*num == (n-1)*z, 'critical_mean')
                prefix = sum(b*q**(j-d)*r**j for j in range(d,n+d))
                check(prefix == r**d*z, 'address_count')
                if a < 1:
                    check((1-a)*prefix/b+r**d*a**n+(rho**d-r**d) == rho**d, 'abel_tail')
                else:
                    check(prefix+rho**d*b*d == rho**d*b*(n+d), 'critical_cut')
        for m in range(2,12):
            check(Q(m,q)**d * Q(1,m)**d == rho**d, 'reweighting')
        for amplitude in (Q(0), Q(-2), Q(7,3)):
            total = amplitude**2 / (1-rho)
            partial = sum(q**j*(amplitude*rho**j)**2 for j in range(d))
            check(total-partial == total*rho**d, 'branch_square_tail')
for i in range(-12,13):
    for j in range(-12,13):
        c = Q(-3,4)
        head = (c*i)**2 + (c*j)**2
        follow = (c**3*i)**2 + (c**3*j)**2
        check(follow == Q(81,256)*head and (not head or follow < head/2), 'two_taps')
for u in (Q(1,11),Q(1,2),Q(1),Q(7,3)):
    v=1/u
    for f in (Q(-1),Q(0),Q(3,5)):
        for t in (Q(1),Q(7,3)):
            check((v*f)*(u*t) == (u*f)*(v*t) == f*t, 'null_lags')
for name,n in sorted(counts.items()):
    print(name,n)
print("PASS",sum(counts.values()))
