# Exakte Nachrechnung des reduzierten Modells (eigene Implementierung)
from fractions import Fraction as Q
import random
C=lambda z:(1-z*z)/(1+z*z)
S=lambda z:2*z/(1+z*z)
def sim(k,t,opt,drv,res,n=12,m0=(0,0),vac=None):
    L=[[Q(0)]*20,[Q(0)]*20]; L[0][1]=Q(t); m=[Q(x) for x in m0]; r=[Q(x) for x in res]; out=[]; vac=vac or {}
    E0=Q(t)**2+sum(x*x for x in m)+sum(x*x for x in r)+sum(Q(v)**2 for v in vac.values()); acc=Q(0)
    for j in range(n):
        a,b=L[0][1],L[1][2]; L[0][1]=C(k)*a-S(k)*b; L[1][2]=S(k)*a+C(k)*b; row=[]
        for d in (0,1):
            l=L[d][0]; v=Q(vac.get((d,j),0)); g=drv[d]*m[d]
            rn,y=C(g)*r[d]-S(g)*v,S(g)*r[d]+C(g)*v
            q,mn=C(opt[d])*l-S(opt[d])*m[d],S(opt[d])*l+C(opt[d])*m[d]
            m[d],r[d]=mn,rn; L[d]=L[d][1:]+[Q(0)]; acc+=q*q+y*y; row.append((l,mn,rn,y))
        out.append(row)
    return out,E0==acc+sum(x*x for x in m)+sum(x*x for x in r)+sum(x*x for d in (0,1) for x in L[d])
o,ok=sim(Q(2),1,(Q(2),Q(3)),(Q(1),Q(2)),(1,2)); print('Beispiel: A Signal',o[2][0][3],'B Signal',o[3][1][3],'Energie',ok)
rnd=random.Random(1); print('Bilanz',sum(sim(Q(rnd.randint(-5,5),3),rnd.randint(-3,3),(Q(rnd.randint(-4,4),2),Q(rnd.randint(-4,4),3)),(Q(rnd.randint(-3,3)),Q(rnd.randint(-3,3),2)),(rnd.randint(0,3),rnd.randint(0,3)),8)[1] for _ in range(300)),'/300')
o,_=sim(Q(1,1000),1,(Q(2),Q(3)),(Q(1),Q(2)),(1,2)); print('k=1/1000: Licht B %.3g Signal B %.3g'%(float(o[2][1][0]**2),float(o[3][1][3]**2)))
def tr(h,a,b): return [x[0][3] for x in sim(Q(2),1,(Q(2)+h,Q(3)),(Q(1)+h,Q(2)),(1,2),12,(a,0),{(0,2):b})[0]]
for D in (Q(1,10),Q(1,100),Q(1,1000)):
    w,x,y,z=tr(D,D,D),tr(D,0,0),tr(0,D,D),tr(0,0,0)
    print(float(D),'%.6f %.8f'%(float(max(abs(i-j) for i,j in zip(w,z))),float(max(abs(i-j-l+m) for i,j,l,m in zip(w,x,y,z)))))
for th in (0.25,0.6,1.0): print('Mindestanteil',th,{f:int(f>=th)+int(round(1-f,9)>=th) for f in (0.5,0.7,0.9)})
