from fractions import Fraction as F
n=0
for q in range(2,130):
    u=[F(1,q)-(i==0) for i in range(q)]
    v=[F(1,q)-(i==1) for i in range(q)]
    assert sum(u)==sum(v)==0; n+=2
    assert sum(x*y for x,y in zip(u,v))==-F(1,q); n+=1
    assert sum(x*x for x in u)==1-F(1,q); n+=1
    for beta in (-2*(1-F(1,q))/q,2*(1-F(1,q))**2/q):
        ds=1-beta*beta
        assert 0<ds<=1; n+=1
        a=2*beta*beta-1
        # Scaled oblique-to-orthogonal frame: norm is ds*x*x+y*y.
        for x,y in [(F(1),F(0)),(F(0),F(1)),(F(2,3),F(-1,5)),(F(-3,4),F(4,5))]:
            xx=a*x+2*beta*y
            yy=-2*beta*ds*x+a*y
            assert ds*xx*xx+yy*yy==ds*x*x+y*y; n+=1
for d in range(1,33):
    for j in range(-d,d+1):
        t=F(j,d)
        c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
        assert c*c+s*s==1; n+=1
for b in range(16):
    for k in range(16):
        for m in range(21):
            cap=F(1,2**(b+k))
            total=sum((F(1,2**(b+k+1+j)) for j in range(m)),F(0))
            assert total==cap*(1-F(1,2**m)) and total<=cap; n+=2
print(f'{n} exact rational checks PASS (finite algebra only, not a proof of primitive reachability)')
