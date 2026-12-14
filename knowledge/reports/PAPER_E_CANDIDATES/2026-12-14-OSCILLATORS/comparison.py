from fractions import Fraction as F
import mpmath as mp
checks=0
for p in range(2,65):
    for l in range(1,p+1):
        a,b=F(1,p*p),F(1,p**3)
        assert a-l*b==F(p-l,p**3)
        assert a-b==F(p-1,p**3)
        assert -b==F(p-1,p**3)*(-F(1,p-1))
        g=-F(1,p-1); lam=a-b
        x=lam**2*g*(1-g*g)
        assert (x==0)==(p==2)
        checks+=1
print('exact arity/list cases',checks)
mp.mp.dps=70
for p in [10,100,1000,10000,1000000]:
    p=mp.mpf(p);l=2
    a=2*mp.asin(1/p);b=2*mp.asin(mp.sqrt(1-l/p)/p);d=a-b
    print('P',int(p),'P*diff',mp.nstr(p*d,14),'P^2*diff',mp.nstr(p*p*d,14),'phase slow',mp.nstr(mp.floor(p*p)*d,14))
