from quad import Q, R, coerce, floor, zero, one, fraction, clamp
eta=R(81,337)
x,y=R(1),R(0)
total=[zero,zero]
min_v=None
vals=[]
checks=0
for k in range(512):
    for i in range(2):
        sign=1 if i==0 else -1
        w=Q(R(1,2),sign*x*y)
        before=total[i]
        early=before+eta*w
        late=before+w
        for e,prev,cur in ((True,before,early),(False,early,late)):
            count=floor(cur)-floor(prev)
            assert count in (0,1)
            checks+=1
            if count:
                v=cur-floor(cur)
                assert zero<v<one
                checks+=1
                vals.append((k,i,e,v))
                if min_v is None or v<min_v:
                    min_v=v
        total[i]=late
    x,y=-R(3,4)*x-R(7,4)*y,R(1,4)*x-R(3,4)*y
    if k%2==1 and k>=7:
        n=(k+1)//2
        assert min_v is not None and n*min_v < coerce(4)
        checks+=1
# exact local saturated-lamp deadlines for first 16 blocks and two fixed gains
for gain,kappa in ((R(1),R(3,2)),(R(2),R(2))):
    deadlines=[]
    for k,i,e,v in vals:
        if k>=16: break
        l=fraction(gain*v);d=0
        while l<one:
            l=1-(1-l)*(1-clamp(kappa*l))**2
            d+=1
            assert d<16
        deadlines.append((k,d))
    old=0
    for n in range(1,17):
        common=max((d for k,d in deadlines if k<n),default=0)
        assert common>=old
        assert all(d<=common for k,d in deadlines if k<n)
        if common:
            assert any(d>common-1 for k,d in deadlines if k<n)
        old=common
        checks+=3
    print('gain',gain,'kappa',kappa,'least common pause over 16 blocks',old)
print('PASS',checks,'exact quadratic finite controls; 512 blocks and 253 even horizons; test constant 4 is empirical, not the proved uniform constant')
