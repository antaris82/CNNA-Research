from fractions import Fraction as F
from itertools import product
checks=0
def ck(p):
 global checks
 assert p
 checks+=1
def contrast(vals):
 return 2*(vals[2]+vals[3])-sum(vals[i] for i in [0,1,4,5])
for r,u,t,idx in product([F(-3,2),F(0),F(1,2),F(1),F(2)], [F(-2),F(-1,2),F(0),F(1,2),F(2)], [F(-2),F(-1,2),F(0),F(1,2),F(2)], range(48)):
 x=u*t
 c=(1-x*x)/(1+x*x);s=2*x/(1+x*x)
 E0=r*r;Ep=Em=(r*c)**2;G=(r*s)**2
 ck(Ep+G==E0);ck(G==4*r*r*x*x/(1+x*x)**2);ck(0<=G<=E0)
 if x==1:ck(Ep==Em==0 and G==E0)
 # Positive quadratic on an affine scalar/vector embedding, including offset.
 a=F(idx%7-3,3); b=F(idx%5-2,4); c0=F(idx%11-5,5); d=F(idx%3-1,2)
 Q=lambda v:(a+b*v)**2+(c0+d*v)**2
 q0,qp,qm=Q(0),Q(t),Q(-t);sig=(b*t)**2+(d*t)**2
 ck(qp+qm==2*(q0+sig))
 e=max(F(0),E0-q0,qp-Ep,qm-Em)
 ck(G+sig<=2*e)
 # Affine readout gain and baseline across equally spaced symmetric pairs.
 g=F(idx%7+1,3); gs=F(idx%5-2,37); b0=F(idx%9-4,2); bs=F(idx%7-3,13)
 times=[-5,-3,-1,1,3,5]; actual=[Ep,Em,E0,E0,Em,Ep]; comparator=[qp,qm,q0,q0,qm,qp]
 def acquire(v):return [(g+gs*i)*x+b0+bs*i for i,x in zip(times,v)]
 act=acquire(actual);cmp=acquire(comparator)
 ck(contrast(act)==4*g*G);ck(contrast(cmp)==-4*g*sig);ck(contrast(cmp)<=0)
 eps=F(1,20);errors=[eps*((idx+j)%3-1) for j in range(6)]
 measured=[a+b for a,b in zip(cmp,errors)];measact=[a+b for a,b in zip(act,errors)]
 ck(abs(contrast(measured)-contrast(cmp))<=8*eps);ck(contrast(measured)<=8*eps)
 ck(abs(contrast(measact)-4*g*G)<=8*eps)
 # Sharp worst-case symmetric one-sided fit: constant quadratic, zero signal term.
 e0=G/2; q0=E0-e0;ck(q0>=0 and E0<=q0+e0 and q0<=Ep+e0 and q0<=Em+e0)
# Non-affine baseline drift is not eliminated (negative control).
ck(contrast([F(i*i) for i in [-5,-3,-1,1,3,5]])!=0)
# No sign test at zero coupling or zero preload; both are included above.
print('exact rational scalar checks:',checks)
