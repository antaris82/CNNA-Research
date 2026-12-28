# Claude: exact check of the angle derivation and of the uniqueness argument for (2,6,2). Standard library only.
from fractions import Fraction as F
lam=lambda q,r,k:F(r-q,(q+1)*(r-1))*(1-F(1,q**(2*k)))
n=0
for q in range(2,15):
    assert F(q-1,q)*(1+F(1,q-1))==1                       # norm of E_i
    for r in range(q+1,40):
        l1=F((r-q)*(q-1),q*q*(r-1))
        for k in range(1,9):
            m=[F(1,q**(k-i)) for i in range(1,k+1)]
            Am=[l1*a*sum(b*b for b in m) for a in m]        # A = l1 <.,m> m
            L=l1*sum(x*x for x in m); assert Am==[L*x for x in m] and L==lam(q,r,k)<F(1,q+1); n+=1
for k in range(2,12):
    r=5+F(3,4**(k-1)-1); assert F(r-2,1)*(1-F(1,4**k))/(3*(r-1))==F(1,4) and (r.denominator==1)==(k==2)
print("PASS",n,"triples; r = 5 + 3/(4^(k-1)-1) is an integer only for k = 2, r = 6 (k = 2..11)")
