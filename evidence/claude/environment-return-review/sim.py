from fractions import Fraction as Q
import random
c=Q(-3,4);d=Q(7,32);w=Q(7,64)
def step(st,x=Q(0)):
    a,b,e,A,B=st   # aktive Moden an a, b, aussen; x = Amplitude an der Oeffnung von A
    return (c*b, e, c*a-2*x, A+[d*a+c*x], B+[d*b])
def run(x,t,n):
    st=(Q(0),Q(0),Q(t),[],[]); st=step(st,Q(x))
    for _ in range(n-1): st=step(st)
    return st
def sq(l): return sum(v*v for v in l)
def full(x,t,n=30):
    a,b,e,A,B=run(x,t,3*n); k=1/(1-c**4)
    # Rest exakt: jede aktive Mode durchlaeuft Zyklus der Laenge 3
    EA=sq(A)+k*d*d*(a*a+c*c*b*b+c*c*e*e); EB=sq(B)+k*d*d*(b*b+e*e+c*c*a*a)
    return EA,EB
ok=0
for x in range(-4,5):
    for t in range(-4,5):
        X=Q(x*x);Y=w*t*t; r=full(x,t,2); ok+= r==((18*X+9*Y)/25,(7*X+16*Y)/25) and sum(r)==X+Y
print('Formel',ok,'/81')
ok=0
for _ in range(500):
    x,t=random.randint(-5,5),random.randint(-5,5);n=random.randint(1,15)
    u=run(x,t,n);v=run(x,0,n);z=run(0,t,n);m=run(x,-t,n)
    ok+= sq(u[3])==sq(v[3])+sq(z[3]) and sq(u[4])==sq(v[4])+sq(z[4]) and sq(u[3])==sq(m[3]) and sq(u[4])==sq(m[4])
print('keine Interferenz zwischen Signal und Umgebung',ok,'/500')
# dynamische Speicher mit gemeinsamem Auslauf: zwei Speicher (a,b), Auslaufkopplung g=(ga,gb), Umlauf fest
import math
def drain(a,b,ga,gb,n=400,k=0.3):
    N=math.hypot(ga,gb); out=0
    for _ in range(n):
        h=(a*ga+b*gb)/N; out+=(k*h)**2*1.0; q=1-math.sqrt(1-k*k); a-=q*h*ga/N; b-=q*h*gb/N
    return a,b,out
for g in ((1,1),(1,2),(1,0),(0.1,1)): r=drain(1.,0.,*g); print('Auslauf',g,'Rest A %.4f B %.4f abgefuehrt %.4f'%(r[0]**2,r[1]**2,r[2]))
