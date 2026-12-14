from fractions import Fraction as Fr
import math
bad=0; worst=0
for P in range(2,301):
    lam=Fr(P-1,P**3); a=2*lam-1; C=2*a*a-1
    r=[Fr(1),a]
    while len(r)<=2*P+2: r.append(2*a*r[-1]-r[-2])
    k1=next(k for k in range(P+1) if 2*r[2*k]**2<1)
    def EL(k):
        x=float(r[2*k]); y=-math.sqrt(max(0,1-x*x)); return (x+y)**2/2
    m=min(EL(k1-1),EL(k1)); h=float(4*lam*(1-lam)); t=4*math.asin(math.sqrt(float(lam)))**2
    worst=max(worst,m/h)
    if m>h+1e-15 or h>t+1e-15: bad+=1
print("nearest<=4lam(1-lam)<=4asin^2 for P=2..300; violations",bad,"max ratio",round(worst,4))
