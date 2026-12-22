from fractions import Fraction as Q
from math import comb
import itertools
count=0
def check(p):
    global count
    assert p
    count+=1
# Native coefficient and actual free-band scalar filter formulas.
for e0 in range(1,17):
    e=Q(e0,16)
    d=1-e*e
    f=Q(1); c=Q(1)
    for n in range(1,18):
        c*=Q(2*n-1,2*n)
        prev=f
        f+=c*d**n
        check(c==Q(comb(2*n,n),4**n))
        check(1<=prev<=f)
        check(0<=1-e*f<=Q(comb(2*n+2,n+1),4**(n+1))*d**(n+1)/e)
        for m0 in range(1,e0+1):
            m=Q(m0,16)
            check(m<=m*f<=m/e)
# Alternative cubic sign filter; exact rational controls of the proved defect.
for e0 in range(1,21):
    e=Q(e0,20); g=e; f=Q(1)
    for n in range(6):
        check(g==e*f)
        check(e<=g<=1)
        err=(1-e)*(1-e/2)**n
        check(0<=1-g<=err)
        for m0 in range(e0+1):
            m=Q(m0,20)
            check(m<=m*f<=m/e<=m*f+err)
        g+=g*(1-g*g)/2
        f+=f*(1-e*e*f*f)/2
# True convolution on integer coordinates, not a tree-distance metric.
def mask(f,allowed): return {k:v for k,v in f.items() if allowed(k)}
def step(f,a,dx):
    ms={k+j for k in f for j in (-dx,0,dx)}
    return {k: a*(f.get(k-dx,0)+2*f.get(k,0)+f.get(k+dx,0)) for k in ms}
def value(f,k): return f.get(k,0)
def filt(f,a,dx,N):
    g=dict(f); p=dict(f); c=Q(1)
    for n in range(1,N+1):
        c*=Q(2*n-1,2*n)
        p=step(p,a,dx)
        for k,v in p.items():g[k]=g.get(k,0)+c*v
    return g
for seed,offset,a,N in itertools.product(range(5), (0,1), (Q(1,4),Q(3,17),Q(0)),range(6)):
    full={j:Q((j*seed+3*j*j+1)%13-6,7) for j in range(-6,7)}
    allowed=lambda j: j>=2
    restrict=lambda f:{(j-offset)//2:v for j,v in f.items() if (j-offset)%2==0}
    region=lambda j: allowed(2*j+offset)
    p=mask(filt(mask(full,allowed),a,2,N),allowed)
    q=mask(filt(mask(restrict(full),region),a,1,N),region)
    for j in range(-15,16):
        check(value(p,2*j+offset)==value(q,j))
        check(abs(j)<=6+N or value(q,j)==0)
# Boundary negative control for Q D^2 Q vs (Q D Q)^2 on a single cell.
imp={0:Q(1)}
Q0=lambda j:j==0
check(value(mask(step(step(imp,Q(1),1),Q(1),1),Q0),0)==6)
check(value(mask(step(mask(step(imp,Q(1),1),Q0),Q(1),1),Q0),0)==4)
# Scalar spectral variance: equal means need not determine the disturbance.
for a,b,w in itertools.product((Q(j,8) for j in range(9)),(Q(j,8) for j in range(9)),(Q(j,8) for j in range(9))):
    v=1-w
    mu=w*a+v*b
    var=w*a*a+v*b*b-mu*mu
    check(var==w*v*(a-b)**2)
    check(var>=0)
    if w>0 and v>0 and a!=b:check(var>0)
check((Q(1,4)**2+Q(3,4)**2)/2-Q(1,2)**2==Q(1,16))
print('EXACT_RATIONAL_PASS',count)
# Separately labelled floating noncommuting matrix control. Not a collision replay.
import numpy as np
ncount=0; maxnorm=0.0
for angle in (0.21,0.47,0.89):
    U=np.array([[np.cos(angle),-np.sin(angle)],[np.sin(angle),np.cos(angle)]],complex)
    A=np.diag([.25,.75])
    for phase in (.2,.9,1.3):
        psi=np.array([np.cos(phase),1j*np.sin(phase)],complex)
        P=np.eye(2)-np.outer(psi,psi.conj())
        K=np.zeros((2,2),complex)
        for n in range(1,17):
            Un=np.linalg.matrix_power(U,n)
            K+=Un.conj().T@A@Un
            sig=np.linalg.norm(P@K@psi)
            tau=np.vdot(psi,K@psi).real
            for eps in (0.0005,0.002,0.01):
                Wm=np.diag(np.exp(1j*eps*np.diag(A)))@U
                Wp=np.diag(np.exp(-1j*eps*np.diag(A)))@U
                pm=np.linalg.matrix_power(Wm,n)@psi
                pp=np.linalg.matrix_power(Wp,n)@psi
                a=P@Un.conj().T@pm;b=P@Un.conj().T@pp
                loss=np.sqrt((np.linalg.norm(a)**2+np.linalg.norm(b)**2)/2)
                read=-np.vdot(pm,pp).imag/(2*eps)
                assert abs(loss-eps*sig)<=n*n*eps*eps/2+2e-13
                assert abs(read-tau)<=2*n**3*eps**2/3+2e-10
                maxnorm=max(maxnorm,abs(loss-eps*sig))
                ncount+=2
print('MATRIX_NUMERIC_PASS',ncount,'max_absolute_amplitude_remainder',maxnorm)
