from fractions import Fraction as F
from itertools import product

c,d,w = F(-3,4),F(7,32),F(7,64)
count = 0
for x,t,z in product(range(-4,5),range(-6,7),range(3)):
    a,b,e = F(0),F(0),F(t)
    left,right = [],[]
    stock = x*x+w*t*t+z*z
    for step in range(1,19):
        u = x if step==1 else 0
        left.insert(0,c*u+d*a)
        right.insert(0,d*b)
        a,b,e = c*b,e,c*a-2*u
        ea,eb = [sum(v*v for v in bank) for bank in [left,right]]
        assert ea+eb+w*(a*a+b*b+e*e)+z*z==stock
        assert left[-1]==c*x
        if step>=2:
            assert right[-2]==d*t
        if step>=3:
            assert right[-3]==-2*d*x
        aa = ea+w*(a*a+c*c*(b*b+e*e))/(1+c*c)
        bb = eb+w*(b*b+e*e+c*c*a*a)/(1+c*c)
        assert aa==F(18,25)*x*x+F(9,25)*w*t*t
        assert bb==F(7,25)*x*x+F(16,25)*w*t*t
        count+=1
print(count,'exact time slices passed')
