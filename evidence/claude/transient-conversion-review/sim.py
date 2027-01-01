from fractions import Fraction as Q
import random
def coll(a,b,u): k=Q(2,3)*(a+b+u); return a-k,b-k,u-k
for v in ((3,0,0),(2,1,0),(2,-2,3),(2,-2,-3),(0,0,3)): print(v,*map(str,coll(*v)))
def shared(a,b,us):
    for u in us: a,b,z=coll(a,b,u)
    return a,b
print('Speicher, Start (1,0), leer, 30 Schritte',*map(float,shared(Q(1),Q(0),[0]*30)))
# Ausloesung einer Reserve r durch t bei Vorlauf u (Bestand: turn(z)): Anteil (2z/(1+z^2))^2
rel=lambda z:(2*z/(1+z*z))**2
for z in (Q(1,10),Q(1,2),Q(1),Q(2)): print('z=ut',z,'freigesetzter Anteil',float(rel(z)))
# gemeinsame Reserve, erst Kontakt A, dann B; Quelle (cos,sin) mit u*t=1 bei vollem Einzelsignal
import math
for g in (0,15,30,45,60,75,90):
    za,zb=math.cos(math.radians(g)),math.sin(math.radians(g)); ra=rel(za); rb=(1-ra)*rel(zb)
    print('Winkel',g,'Reserve an A %.3f an B %.3f Rest %.3f'%(ra,rb,1-ra-rb))
