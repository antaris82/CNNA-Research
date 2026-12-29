# Claude, 29 Dec 2026. Independent numeric/exact checks for the D.2 time review. mpmath, 40 digits.
from fractions import Fraction as Fr
from mpmath import mp, mpf, acos, sqrt, cos, sin, sinh, cosh, log, pi
import random
mp.dps = 40
g = lambda P: mpf(P-1)/mpf(P)**3
A = lambda P: 1-8*g(P)*(1-g(P))
def tick(P, phi):
    a = A(P); return ((1-a)**2+a*(2-2*cos(phi)))/(1-a*a)
m = max(abs(tick(P, k*pi/60)-(cosh(-log(A(P)))-cos(k*pi/60))/sinh(-log(A(P)))) for P in (2,3,5,9,40,300) for k in range(1,60))
print("1 closed form (cosh a-cos phi)/sinh a, max deviation", mp.nstr(m,3))
print("2 P, inf over (0,pi] of tick/phi, 1-a^2/6, minimiser/a")
for P in (2,3,4,5,10,50):
    a = -log(A(P)); v,k = min((tick(P,pi*k/20000)/(pi*k/20000),k) for k in range(1,20001))
    print("  ",P,mp.nstr(v,9),mp.nstr(1-a*a/6,9),mp.nstr(pi*k/20000/a,5))
random.seed(5); bad = 0
for _ in range(400):
    P = random.choice((4,5,8,13)); a = -log(A(P)); n = random.randint(1,40)
    th = [mpf(random.random())*random.choice((mpf('0.05'),1,pi)) for _ in range(n)]
    bad += sum(tick(P,t) for t in th) < (1-a*a/6)*sum(th)
print("3 uneven rows below (1-a^2/6)*length, P>=4:", bad, "of 400")
mul = lambda z,w: (z[0]*w[0]-z[1]*w[1], z[1]*w[0]+z[0]*w[1]); inv = lambda z: (z[0],-z[1])
def pw(z,n):
    r = (mpf(1),mpf(0))
    while n:
        if n&1: r = mul(r,z)
        z = mul(z,z); n >>= 1
    return r
B = lambda P: (2*g(P)-1, 2*sqrt(g(P)*(1-g(P))))
rot = lambda P: (A(P), -sqrt(1-A(P)**2))
m = 0
for P in range(2,60):
    q = mul(B(P+1),inv(B(P))); d = pw(mul(rot(P+1),inv(rot(P))),2); r = pw(q,4)
    m = max(m,abs(r[0]-d[0])+abs(r[1]-d[1]))
print("4 (B_{b+1} conj B_b)^4 = drive_b, max deviation", mp.nstr(m,3))
print("5 T, P, read of two neighbouring runs, (cos 2T, sin 2T), cost/(8T), survival, exp(-16T)")
for T in (mpf('0.1'),mpf('0.3')):
    for P in (30,300,3000):
        n = int(T*P*P); r = mul(pw(B(P+1),n),inv(pw(B(P),n))); ph = 4*acos(mul(B(P+1),inv(B(P)))[0])
        print("  ",mp.nstr(T,3),P,[mp.nstr(x,7) for x in r],[mp.nstr(f(2*T),7) for f in (cos,sin)],mp.nstr(n*tick(P,ph)/(8*T),7),mp.nstr(A(P)**(2*n),7),mp.nstr(mp.exp(-16*T),7))
print("6 power k of the outlet ratio: limiting cost/angle", [(k,str(Fr(4+k*k,4*k))) for k in (1,2,3,4)])
