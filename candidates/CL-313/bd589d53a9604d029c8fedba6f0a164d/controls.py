"""Exact scalar controls of the chosen Cayley contact, not a laboratory simulation."""
from fractions import Fraction as Q
from itertools import product
vals=[Q(i,20) for i in range(-40,41)]
levels=[Q(i,12) for i in range(1,13)]
checks=0;cases=0
for u,t in product(vals,repeat=2):
    q=u*t;x=q*q;D=1+x
    release=4*x/(D*D); charge=(1-x)/D
    assert charge*charge+release==1
    for a in levels:
        s=a*a
        cross=x*(1+s)**2-s*(1+x)**2
        assert cross==(x-s)*(1-s*x)
        assert (cross>=0)==(a<=abs(q)<=1/a)
        assert (release>=4*s/(1+s)**2)==(cross>=0)
        if cross>=0:assert u*u+t*t>=2*a
        cases+=1;checks+=3
    if abs(q)==1:assert u*u+t*t>=2
    if u*t==1:assert charge==0
assert Q(16,25)==4*Q(1,4)/(1+Q(1,4))**2==4*4/Q(25)
assert (1-Q(1,4))/(1+Q(1,4))==Q(3,5)
assert (1-4)/Q(5)==-Q(3,5)
assert Q(1)**2+Q(1)**2==2
print('exact threshold cases',cases,'cross-multiplied assertions',checks,'plus budget and unit identities')
print('q=1/2 or 2: transfer=16/25, residual amplitudes +3r/5 and -3r/5')
print('matched |q|=1: joint reference+signal energy >=2, attained at u=t=1')
