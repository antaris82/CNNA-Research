# Reduzierte Modelle zum Bericht (exakte Brueche bzw. Gleitkomma, kein Satz auf Omega)
from fractions import Fraction as Q
import random, math
import numpy as np
def arm(r,lights,vacs):
    m=Q(0);out=[];spent=[]
    for l,v in zip(lights,vacs):
        den=1+m*m; y=(2*m*r+(1-m*m)*v)/den; r2=((1-m*m)*r-2*m*v)/den
        out.append(y);spent.append(-m);m=l;r=r2
    return r,m,out,spent
rnd=random.Random(7);ok=0
for _ in range(4000):
    n=rnd.randint(1,8);R=Q(rnd.randint(-4,4));L=[Q(rnd.randint(-3,3)) for _ in range(n)];V=[Q(rnd.randint(-3,3)) for _ in range(n)]
    r,m,o,h=arm(R,L,V)
    ok+= R*R+sum(x*x for x in L)+sum(x*x for x in V)==r*r+m*m+sum(x*x for x in o)+sum(x*x for x in h)
print('Energiebilanz',ok,'/4000')
for t in (Q(1,100),Q(1,10),Q(1,2),Q(1),Q(2)):
    y=2*3*t/(1+t*t); print('t',float(t),'y',round(float(y),4),'y^2/t^2',round(float(y*y/t/t),3))
def rival(th,k=.2,n=4000,eps=1e-6):
    a,b=math.cos(th),math.sin(th)
    for i in range(n):
        if min(a*a,b*b)<eps: return a*a,b*b,i
        t=k*a*b*(b*b-a*a);d=1+t*t;a,b=((1-t*t)*a-2*t*b)/d,(2*t*a+(1-t*t)*b)/d
    return a*a,b*b,n
for g in (10,30,44,44.9,45,45.1,60): print('Winkel',g,'Ende A %.6f B %.6f Schritte %d'%rival(math.radians(g)))
rng=np.random.default_rng(11)
for g in (15,30,45,60,75):
    th=np.full(20000,math.radians(g))
    for _ in range(6000): th+=0.15*np.sin(2*th)*rng.choice([-1.,1.],size=th.size)
    print('Winkel',g,'B gewinnt %.3f | g/90 %.3f | sin^2 %.3f'%(np.mean(np.sin(th)**2>.5),g/90,math.sin(math.radians(g))**2))
