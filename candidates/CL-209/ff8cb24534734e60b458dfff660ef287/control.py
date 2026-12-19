from fractions import Fraction as F
from itertools import product

z,o,h=F(0),F(1),F(1,2)
src=(o,z)
dst=(z,o)
pr=((o,z),(z,z))
qr=((z,z),(z,o))
ident=((o,z),(z,o))
null=((z,z),(z,z))
mix=((h,h),(h,h))

def mv(m,v):
    return tuple(sum(a*b for a,b in zip(row,v)) for row in m)

def reflect(m,v):
    return tuple(2*a-b for a,b in zip(mv(m,v),v))

def dist2(a,b):
    return sum((x-y)**2 for x,y in zip(a,b))

for n in range(7):
    for word in product((pr,qr,ident,null),repeat=n):
        u=src
        for p in word:
            u=reflect(p,u)
        assert dist2(u,dst)==2
assert reflect(mix,src)==dst
assert mv(pr,mv(mix,src))!=mv(mix,mv(pr,src))
assert mv(qr,mv(mix,src))!=mv(mix,mv(qr,src))
print('PASS rational 2D boundary control: 5461 aligned words have squared error 2; one crossing reflection routes exactly in the toy model.')
