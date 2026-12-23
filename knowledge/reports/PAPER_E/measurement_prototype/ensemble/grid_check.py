"""Small independent checks. Exact arithmetic in Q(sqrt(7)), stdlib only."""
from fractions import Fraction as F
def sign(a, b):
    # sign(a+b*sqrt(7)), comparing squares only for opposite signs
    if a < 0: return -sign(-a, -b)
    if a == 0: return (b > 0) - (b < 0)
    if b >= 0: return 1
    d = a*a - 7*b*b
    return (d > 0) - (d < 0)
def orbit(count):
    x,y=F(1),F(0)
    for k in range(count):
        assert x*x+7*y*y==1
        yield x*y
        x,y=(-3*x-7*y)/4,(x-3*y)/4
for n in [1,2,3,4,5,7,8,11,16]:
    for q in [F(0),F(1,4)]:
        a=[(j+q)/n for j in range(n)]
        b=[1-r for r in a] if q else list(a)
        sa=sb=F(0)
        ca=cb=0
        for k,r in enumerate(orbit(96)):
            sa+=r
            sb-=r
            A=[int(sign(t+F(1,2)-1,sa)>=0) for t in a]
            B=[int(sign(t+F(1,2)-1,sb)>=0) for t in b]
            a=[t+F(1,2)-z for t,z in zip(a,A)]
            b=[t+F(1,2)-z for t,z in zip(b,B)]
            ca+=sum(A)
            cb+=sum(B)
            if q:
                assert all(x+y==1 for x,y in zip(A,B))
            if n==2 and q==0 and k==0: assert A[1]==B[1]==1
            L=F(n*(k+1),2)+q-ca
            assert sign(L,n*sa)>=0 and sign(L-1,n*sa)<0
            assert abs(F(sum(A)*sum(B),n*n) - (F(1,4)-7*r*r)) <= F(2,n)
            for x,y in ((A,r),(B,-r)):
                z=F(sum(x),n)-F(1,2)
                assert sign(z+F(1,n),-y)>0 and sign(z-F(1,n),-y)<0
        print(f'n={n:2d} shift={str(q):3s} blocks={k+1} marks={ca}/{cb} OK')
