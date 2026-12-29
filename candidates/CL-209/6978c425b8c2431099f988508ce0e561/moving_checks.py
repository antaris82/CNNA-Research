from fractions import Fraction as F
from itertools import product
from math import sqrt

# Rational unit rotations and arbitrary perturbed vector. Exact squared estimate.
def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[1]*w[0]+z[0]*w[1])
def sub(z,w): return (z[0]-w[0],z[1]-w[1])
def sq(z): return sum(t*t for t in z)
def scale(r,z): return tuple(r*t for t in z)
count=0
for t,x,y,r in product(range(-5,6),range(-4,5),range(-4,5),[F(1,3),F(1),F(3),F(25)]):
    t=F(t,5); q=((1-t*t)/(1+t*t),2*t/(1+t*t))
    z=(F(x,7),F(y,7))
    pert=(F(x+2,13),F(y-3,11))
    u=tuple(a+b for a,b in zip(z,pert))
    assert sq(q)==1
    du=scale(r,sub(mul(q,u),u));dv=scale(r,sub(mul(q,z),z))
    assert sq(sub(du,dv))<=4*r*r*sq(pert)
    count+=1
# Constant 2 in the norm is attained for -I.
assert sq(sub((-F(1),F(0)),(F(1),F(0))))==4
# Native p=n², lower tick h≥1/P, cap δ=n^-3, r≤P.
for n in range(2,301):
    P=n*n; δ=F(1,n**3)
    assert P*δ==F(1,n)
    # squared combined estimate with the existing 290/n² ideal bound
    assert 2*(4*P*P*δ*δ)+2*F(290,n*n)==F(588,n*n)
    count+=1
# Adjacent details are orthonormal: abstract two-axis exact arithmetic control.
old=(F(1),F(0));new=(F(0),F(1))
assert sq(sub(old,new))==2
for n in range(2,101):
    δ=F(1,n**3); approx=(δ,F(1))
    assert sq(sub(approx,new))==δ*δ
    assert sq(sub(approx,old))>=F(1,4)
    count+=1
# Exact unit transport: perturb the chosen quarter-turn by a small rational rotation.
def rotation(t): return ((1-t*t)/(1+t*t),2*t/(1+t*t))
for n in range(2,101):
    gamma=F(1,2*n**3)
    transport=mul((F(0),F(1)),rotation(gamma))
    eta=2*gamma
    assert sq(transport)==1 and sq(sub(transport,new))<=eta*eta
    native_control=rotation(F(1,n*n))
    round_=mul(native_control,native_control)
    chord=2*abs(native_control[1])
    assert sq(sub(round_,old))==chord*chord
    output=mul(round_,transport)
    lower=max(F(0),1-eta-chord)
    assert sq(sub(output,old))>=lower*lower
    count+=1
# Interleaved chart comparison bookkeeping: both ideal and perturbed rotations are isometries.
for seed,N in product(range(8),range(1,9)):
    actual=ideal=(F(1),F(0))
    budget=F(0)
    for i in range(N):
        e=F(1,2**(seed+i+3))
        comp=rotation(e)
        response=rotation(F((seed+i)%5-2,7+i))
        actual=mul(response,mul(comp,actual))
        ideal=mul(response,ideal)
        budget+=2*e
        assert sq(actual)==sq(ideal)==1
        assert sq(sub(actual,ideal))<=budget*budget
        assert budget<=F(1,2**(seed+1))
        count+=1
print('exact rational assertions/groups:',count)
print('norm bound sqrt(290)+2 =',sqrt(290)+2)
print('squared triangle variant 588/n², sqrt(588)=',sqrt(588))
print('scalar checks only; actual Ω source and kernel verification separate')
