from fractions import Fraction as Q
from itertools import product
c=0
for left,right in product(range(1,21),repeat=2):
    z={(0,-1):Q(2),(0,1):Q(3)}
    for t in range(2*(left+right)):
        f={}
        for (x,i),a in z.items():
            if x in (-left,right):
                k=(x,-i); a=a if i==1 else -a
            else:k=(x,i)
            f[k]=f.get(k,Q(0))+a
        for i,d,a in [(-1,left,Q(-2)),(1,right,Q(3))]:
            if 0<t<=2*d:
                assert f.get((0,-i),0)==(a if t==2*d else 0);c+=1
        assert sum(a*a for a in f.values())==13;c+=1
        z={}
        for (x,i),a in f.items():z[(x+i,i)]=z.get((x+i,i),0)+a
for d in range(1,101):
    i,j=1,0
    for t in range(2*d+1):
        assert ((i,j)==(-1,0))==(t==2*d);c+=1
        if j==d:i=-i
        j+=i
for I,W,offset,scale,read,drift in product(range(1,5),range(2,8),range(-2,3),[Q(1,3),Q(1),Q(4,3)],range(-2,3),range(-2,3)):
    if I>=W:continue
    z=Q(I,W);r=Q(read);H=Q(drift)*W
    X=r+z*H;Y=Q(1,4)*r+H
    assert W*X-I*Y==(W-Q(I,4))*r;c+=1
    S=scale*W;J=scale*I
    assert S*X-J*Y==(S-Q(1,4)*J)*r;c+=1
    for zh in [Q(1,5),Q(1,2),Q(4,5)]:
        dd=(z-zh)*H/(1-Q(1,4)*zh)
        rh=r+dd;Hh=H-Q(1,4)*dd
        assert (rh+zh*Hh,Q(1,4)*rh+Hh)==(X,Y);c+=1
        rfit=(X-zh*Y)/(1-Q(1,4)*zh)
        assert rfit==rh;c+=1
        for dx,dy in [(Q(-1,7),Q(2,9)),(Q(0),Q(0))]:
            fit=(X+dx-zh*(Y+dy))/(1-Q(1,4)*zh)
            assert abs((1-Q(1,4)*zh)*(fit-r))<=abs(dx)+zh*abs(dy)+abs(z-zh)*abs(H);c+=1
    for dI,dW in [(Q(1,7),Q(-1,9)),(Q(-1,7),Q(1,9))]:
        w=W+dW;i=I+dI;zh=i/w
        assert w*abs(zh-z)<=abs(dI)+abs(dW);c+=1
for dist,delay,age0,age1,t0,width in product(range(1,8),range(5),range(5),range(5),range(3),range(1,5)):
    a=1+dist+delay+t0+age0;b=1+dist+delay+t0+width+age1
    assert (b-age1-dist)-(a-age0-dist)==width;c+=1
    assert b-a==width+age1-age0;c+=1
print('PASS',c,'exact rational and integer controls')
