from fractions import Fraction as F
from itertools import product
# Exact rational recurrence: one scalar fresh output per source step,
# moved into an initially blank sibling mouth and shifted without overwrite.
# This is a finite control of the routing, not a simulation of full Omega.
count=0
for vals in product([F(-2),F(-1,2),F(0),F(1,3),F(2)], repeat=5):
    bank=[]; pending=F(0); budget=F(0)
    for i, fresh in enumerate(vals):
        previous=bank[:]; old=budget
        bank=[fresh]+bank
        budget+=fresh*fresh
        assert bank[1:]==previous and bank[0]==fresh
        assert sum((x*x for x in bank),F(0))==budget==old+fresh*fresh
        for k in range(i+1):
            assert bank[i-k]==vals[k]
            count+=1
        # A repeated stationary swap clears a stored nonzero signed value
        # when the new fresh coordinate is zero.
        a,b=F(0),fresh
        dot=a-b
        out=(a-dot,b+dot)
        assert out==(fresh,F(0)) and sum(z*z for z in out)==a*a+b*b
    assert tuple(reversed(bank))==vals
print('five-step signed input fixtures',5**5)
print('exact retained-age checks',count)
print('routing conservation, silent and overwrite-control PASS')
