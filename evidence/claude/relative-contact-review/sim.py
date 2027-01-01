from fractions import Fraction as Q
c=Q(-3,4); d=Q(7,32)
def step(x,m): return c*x+d*m, -2*x+c*m
def outs(xs,m=Q(0)):
    r=[]
    for x in xs:
        u,m=step(x,m); r.append(u)
    return r,m
def regs(xs):
    y,_=outs(xs); return [((y[i+1]+y[i])/2,(y[i+1]-y[i])/2) for i in range(0,len(y)-1,2)]
def C(xs): return sum(a*a-b*b for a,b in regs(xs))
P1=[0,1,0,0,1,0,0,0]; P2=[0,0,1,0,1,0,0,0]
# Runde n liest Paar (Platz 0 ist sichtbar) -> Paare ab Platz 0
for n,P in (('P1',P1),('P2',P2)):
    for pad in (0,40):
        X=[Q(v) for v in P]+[Q(0)]*pad; Y=[Q(0)]+X+[Q(0)]
        r=regs(X); 
        print(n,pad,'Paar mit 2. Puls',[str(v) for v in regs(X[:])[2]], 'kumulativ A,B',float(sum(2*a*a for a,b in r)),float(sum(2*b*b for a,b in r)),'| um eins verschoben:',float(sum(2*a*a for a,b in regs(Y))),float(sum(2*b*b for a,b in regs(Y))),'Summe C',float(C(X)+C(Y)))
import random
random.seed(5); ok=0
for _ in range(2000):
    X=[Q(random.randint(-3,3)) for _ in range(random.choice([4,6,8,10]))]; 
    y,m=outs(X); lagI=sum(a*b for a,b in zip(X,X[1:])); lagO=sum(a*b for a,b in zip(y,y[1:]))
    ms=[Q(0)]
    for x in X: ms.append(step(x,ms[-1])[1])
    ok+= 2*lagO+d*ms[-2]*ms[-1]-0==2*lagI+d*ms[0]*ms[1]-0
    # C(X)+C(0::X) bei gerader Laenge: 0::X ungerade -> letztes ungepaart
    ok+= C(X)+C([Q(0)]+X)==lagO
print('Identitaeten',ok,'/4000')
# zwei Kontakte, Weg L je Richtung, kalte Leitung: reflektierte / transmittierte Gesamtenergie (translationsinvariant)
def two(xs,Lp,T=600):
    f=[0.0]*(2*Lp); ry=[];rz=0;wy=0
    cc=float(c);dd=float(d)
    for t in range(T):
        a=float(xs[t]) if t<len(xs) else 0.; b=f.pop(0)
        y=cc*a+dd*b; v=cc*b-2*a; f.append(cc*v); wy+=y*y; rz+=(dd*v)**2   # z=dv
    return wy,rz
for L in (1,2,3):
    for n,P in (('Abstand3',P1),('Abstand2',P2)):
        a=two(P,L); b=two([0]+P,L); print('L',L,n,'reflektiert %.4f transm(roh) %.4f'%a,' verschoben gleich',abs(a[0]-b[0])<1e-12, 'Rest', round(2-a[0],4))
print('--- Gruppierung der Studie: Paare (Anschluss,x0),(x1,x2),...')
for n,P in (('P1',P1),('P2',P2)):
    r=regs([Q(0)]+[Q(v) for v in P]+[Q(0)]*9); A=B=Q(0)
    for i,(a,b) in enumerate(r[:7]):
        A+=2*a*a;B+=2*b*b; print(n,'Paar',i+1,str(a),str(b),'| Summe A %.4f B %.4f'%(A,B))
print('--- zwei Ausgaenge zweier Kontakte, gleiche Energie m, Umlauf 2L, L=1')
for m in range(1,9):
    s=[];t=[]
    for k in range(m): s+=[1,0]; t+=[(-1)**k,0]
    a=two(s,1);b=two(t,1);print(m,'gleich R/T %.3f %.3f'%a,' wechselnd R/T %.3f %.3f'%b)
print('--- drei gleiche positive Impulse, nur der Abstand verschieden')
for L in (1,2):
  for sp in range(1,7):
    xs=[0]*(2*sp+1)
    for k in range(3): xs[k*sp]=1
    a=two(xs,L);b=two([0]+xs,L);print('L',L,'Abstand',sp,'R/T %.4f %.4f'%a,'verschoben gleich',max(abs(a[0]-b[0]),abs(a[1]-b[1]))<1e-12)
