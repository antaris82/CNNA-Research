from fractions import Fraction as F
from itertools import product
c,d,w=F(-3,4),F(7,32),F(7,64)

def paired(xs):
    a=b=m=F(0)
    for x,y in zip(xs[::2],xs[1::2]):
        u,m=c*x+d*m,-2*x+c*m
        v,m=c*y+d*m,-2*y+c*m
        a+=(u+v)**2/2
        b+=(u-v)**2/2
    return a+w*m*m/50,b+49*w*m*m/50

def twin(xs):
    a=b=m=n=F(0)
    for x in xs:
        budget=a+b+w*(m*m+n*n)+x*x
        a+=(c*x+d*m)**2
        b+=(d*n)**2
        m,n=c*n,-2*x+c*m
        assert budget==a+b+w*(m*m+n*n)
    aa=a+d*d*(m*m+c*c*n*n)/(1-c**4)
    bb=b+d*d*(n*n+c*c*m*m)/(1-c**4)
    assert aa+bb==sum(x*x for x in xs)
    assert (1+c*c)*(aa-bb)==(1+c*c)*(a-b)+d*d*(m*m-n*n)
    return aa,bb

assert paired([0,0,1,0,0,1])==(F(5959,6400),F(6841,6400))
assert paired([0,0,0,1,0,1])==(F(43,64),F(85,64))
for gap in [2,3]:
    result=twin([1]+[0]*(gap-1)+[1]+[0]*(gap-1)+[1])
    print(gap,result)
    assert (result[0]>result[1])==(gap==3)
for xs in product([-1,0,1],repeat=7):
    assert twin(xs)==twin((0,)+xs)==twin(xs+(0,0))
print(3**7,'histories passed')
