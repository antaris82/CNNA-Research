from fractions import Fraction as Q
import itertools,random
c=Q(-3,4);d=Q(7,32);w=Q(7,64)
def run(xs,tail=True):
    m=n=EA=EB=Q(0)
    for x in xs:
        a=c*x+d*m;b=d*n;EA+=a*a;EB+=b*b;m,n=c*n,-2*x+c*m
        
    if tail:
        k=d*d/(1-c**4); EA+=k*(m*m+c*c*n*n); EB+=k*(n*n+c*c*m*m)
    return EA,EB
def P(pos): return [Q(1 if t in pos else 0) for t in range(max(pos)+1)]
for s in ((0,2,4),(0,3,6),(0,1,4),(0,2,5),(1,3,5)): print(s,*run(P(s)),*map(float,run(P(s))))
# Energie und Invariante, zufaellig mit Vorzeichen
random.seed(3)
print(all(sum(run([Q(random.randint(-3,3)) for _ in range(random.randint(1,12))]))>=0 for _ in range(10)))
ok=0
for _ in range(3000):
    xs=[Q(random.randint(-3,3)) for _ in range(random.randint(1,12))]; ok+= sum(run(xs))==sum(x*x for x in xs)
print('Energiesumme',ok,'/3000')
# Anteil B fuer N gleiche Impulse im Abstand 2 bzw 3; kein Ausgang verschwindet
for N in (1,2,3,4,8,16,64):
    a,b=run(P([2*k for k in range(N)]));e,f=run(P([3*k for k in range(N)])); g=run([Q((-1)**(t//2)) if t%2==0 else Q(0) for t in range(2*N-1)])
    print(N,'Abstand2 A/N %.4f B/N %.4f'%(a/N,b/N),'| Abstand3 %.4f %.4f'%(e/N,f/N),'| Abstand2 wechselnd %.4f %.4f'%(g[0]/N,g[1]/N))
