from fractions import Fraction as F
import json
import numpy as np
from scipy.integrate import quad
from scipy.linalg import expm
from math import pi

k=[185,184,182,181,180,179,177,176,174,172,170,168,166,164,162,160,157,154,151,148,145,141,138,133,129,124,118,111,103,93,78,0]
s=F(0)
for j,h in enumerate(k,1):
    a,b=F(j-1,32),F(j,32)
    assert F(h,100)**4 <= (4-b*b)*(4-(b+1)**2)
    s += F(h,100*32)*a*a/(a*a+(1-a)**2)
assert s>F(59,100)
lower=(F(59,100)-F(3,16))*F(7,22)
uniform=F(29,36)*lower-F(7,72)
assert lower==F(1127,8800) and uniform==F(1883,316800)>0
assert F(7,4)**2>3
f0=lambda x:(4-x*x)**.25/np.sqrt(pi)
ratio=lambda e:e*(1-e)/(e*e+(1-e)**2)
A0,err=quad(lambda e:(e*e*2*f0(e)*f0(e+1)-e*(1-e)*(f0(e)**2-f0(e+1)**2))/(2*(e*e+(1-e)**2)),0,1,epsabs=1e-10)
flat_limit,err=quad(lambda e:-ratio(e)/2,0,1)
assert abs(flat_limit-(1/4-pi/8))<1e-13
assert A0>float(lower)
X=np.array([[0,1],[1,0]],complex); Z=np.diag([1,-1]); I=np.eye(2); L=np.array([[0,1],[0,0]],complex)
x=np.array([1.,0.],complex)
errs=[]
for e in np.linspace(.05,.95,19):
    H=(e+.5)*I+(e*X-(1-e)*Z)/2
    assert min(np.linalg.eigvalsh(H))>0
    om=np.hypot(e,1-e)
    for t in (0.,.5,2.,4.,11.):
        y=expm(-1j*H*t)@x
        c=-ratio(e)*(1-np.cos(om*t))/2-1j*e*np.sin(om*t)/(2*om)
        errs.append(abs(np.vdot(y,L@y)-c))
assert max(errs)<1e-13
samples=[]
for t in (0,10,100,1000):
    re=quad(lambda e:-ratio(e)*(1-np.cos(np.hypot(e,1-e)*t))/2,0,1,limit=500)[0]
    im=quad(lambda e:-e/np.hypot(e,1-e)*np.sin(np.hypot(e,1-e)*t)/2,0,1,limit=500)[0]
    samples.append([t,re,im])
print(json.dumps(dict(rational_lower_sum_ok=True, quartic_bounds=len(k), A0_lower=str(lower), all_edge_uniform_lower=str(uniform),
                      A0_numerical=A0, flat_limit=flat_limit, matrix_controls=len(errs),max_matrix_error=max(errs),
                      sample_reads=samples, limitation="Numerical controls not proof of convergence; quartic/rational sum assertions exact in Python, not Lean."),indent=2))
