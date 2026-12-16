from fractions import Fraction as Q

def gem(p,q,k):
    profile=Q((p-1)*(q-p),p*p*(q-1))
    return sum(Q(1,p**(2*j)) for j in range(k))*profile

# Actual R249 input: base arity 4, target arity 5, nested roots separated by one edge.
lam1,lam2=gem(4,5,1),gem(4,5,2)
assert (lam1,lam2)==(Q(3,64),Q(51,1024))
for a in [lam1,lam2]:
    assert 4*a*(1-a)<Q(9,20)**2
assert (2*Q(9,20))**2==Q(81,100)
print('R249 arities 4 -> 5, depth 1/2:',lam1,lam2)
print('Both crossing weights ≤ 9/20, certified squared total 81/100.')

# Independent exactly rational 2D controls, not Ω primitives.
# A reflection across unit (c,s) has off-diagonal 2cs and acts
# orthogonally on the coordinate plane. Here the target is x-axis.
choices=[((1-t*t)/(1+t*t),2*t/(1+t*t)) for t in (Q(j,16) for j in range(-12,13))]
n=0
for c,s in choices:
    for d,e in choices:
        u,v=2*c*s,2*s*s-1
        a,b=(2*d*d-1)*u+2*d*e*v,2*d*e*u+(2*e*e-1)*v
        assert a*a+b*b==1
        assert abs(a)<=abs(2*c*s)+abs(2*d*e)
        n+=1
print(f'{n} rational two-cross comparison controls, exit 0.')
