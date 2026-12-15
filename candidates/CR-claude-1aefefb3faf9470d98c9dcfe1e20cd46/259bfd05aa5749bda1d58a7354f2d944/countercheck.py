# Independent exact countercheck for CR-claude-1aefefb3 (Python Fractions; not a proof).
from fractions import Fraction as Fr
from math import gcd
bad=0; steps=0; arities=0
for P in range(2,401):
    lam=Fr(P-1,P**3); c=2*lam-1; tr=2*c                       # q.1 = 2*lambda - 1, trace q.1+q.1
    if P%2:                                                   # odd: P = 2M+1
        M=(P-1)//2; a=4*(P-1)-2*P**3; d=P**3
        u0=-(M+1)**2; v0=(4-2*P*P)*(M+1)**2-P-2               # module's mod-P witness (m = M)
        assert a*u0+P*v0==1, P
        dv=P*v0; u=u0*(1+dv+dv*dv); v=v0**3                   # cube lift
    else:                                                     # even: P = 2M
        M=P//2; X=2*M*(1-2*M*M); a=X-1; d=2*M**3
        u=-(1+X+X*X); v=4*(1-2*M*M)**3
    ok = (d*tr==a) and (a*u+d*v==1) and gcd(a,d)==1 and abs(d)>1
    # integer recurrence (r240Trace): t0=2, t1=a, t_{n+2}=a t_{n+1} - d^2 t_n equals d^n * 2cos(n theta)
    x0,x1=Fr(1),c                                             # Chebyshev: cos(n theta) via x_{n+2}=2c x_{n+1}-x_n
    t0,t1=2,a
    for n in range(0,40):
        steps+=1
        if Fr(t0)!=Fr(d)**n*(2*x0): ok=False
        if n>=1 and x0==1: ok=False                           # no positive return
        if n>=1 and gcd(t1,d)!=1: ok=False                    # next numerator coprime (r240_trace_bezout)
        x0,x1=x1,2*c*x1-x0
        t0,t1=t1,a*t1-d*d*t0
    arities+=1; bad+= (not ok)
print(f"arities P=2..400: {arities}, recurrence steps: {steps}, failures: {bad}")
