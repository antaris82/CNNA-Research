from fractions import Fraction as Q
import json
import math
import platform
import numpy as np
from scipy.integrate import quad_vec
from scipy.linalg import eigh
from scipy.special import eval_chebyu

def mul_E(p):
    return [Q(0)] + p

def sub(a,b):
    return [(a[i] if i<len(a) else Q(0))-(b[i] if i<len(b) else Q(0)) for i in range(max(len(a),len(b)))]

def cheb_u(n):
    a,b=[Q(1)],[Q(0),Q(1)]
    if not n:
        return a
    for _ in range(1,n):
        a,b=b,sub(mul_E(b),a)
    return b

# Integral E^(2k+1) sqrt(4-E²) on [0,2].
# beta substitution, with the factor 1/pi suppressed.
def odd_moment(k):
    z=Q(2,3)
    for j in range(1,k+1):
        z*=Q(2*j,2*j+3)
    return 2**(2*k+3)*z/2

def exact_e_f0_fM_times_pi(M):
    p=cheb_u(M)
    assert all(not c for c in p[1::2])
    return sum(c*odd_moment(k) for k,c in enumerate(p[::2]))

# Independent finite multiplicity matrix. Coordinates:
# a-, R a-, b-, R b-, orthogonal residual of a+.
# The shared plus coefficient c_b is allowed an extra even-profile term
# to check cancellation independently of the precise other ancestor data.
delta=1/7
epsilon_values=(-1,1)
eta_values=(-delta,delta)
rows=[(2,[2,0]),(4,[1,2,4,1]),(6,[3,2,0,3,2,0]),(8,[1,3,4,2,0,5,1,1]),(12,[2]*11+[0])]
def w2(j): 
    return Q(1,8) if j<2 else (1-Q(1,j+1))**2-(1-Q(1,j))**2

def case(M,labels,epsilon,eta,times):
    assert len(labels)==M and labels[-1]<2 and all(labels[i]>=2 for i in range(1,M-1,2))
    p2=math.prod(w2(j) for j in labels)
    s=float(p2)**0.5*(1 if labels[-1]==0 else -1)
    r=math.hypot(delta,eta)
    h,d=eta/r,delta/r
    base=np.array([[1+delta,-1j*eta],[1j*eta,1-delta]],complex)
    B=np.zeros((5,5),complex)
    B[:2,:2]=B[2:4,2:4]=base
    B[4,4]=1-delta
    lam,V=eigh(B)
    A=np.zeros((5,5),complex)
    plus=np.array([0,0,0,s,math.sqrt(1-s*s)],complex)
    minus=np.array([1,0,0,0,0],complex)
    X=np.outer(plus,minus)+np.outer(minus,plus)
    Y=-1j*np.outer(plus,minus)+1j*np.outer(minus,plus)
    J=np.diag([1,1,-1,1,1])
    maxerr=0.
    count=0
    phi=(-1)**(M//2)
    if M>2:
        extra_coeff=0.1
    else:
        extra_coeff=0.
    def initial(E):
        f0sq=math.sqrt(max(0,4-E*E))/math.pi
        # Work with f0 factored out; E-integration supplies f0².
        P=math.sqrt(3/8)
        m=s*phi*eval_chebyu(M,E/2)/math.sqrt(2)
        c=s*P+extra_coeff*eval_chebyu(2,E/2)
        x=np.array([epsilon/math.sqrt(2),0,m,c,(P-s*c)/math.sqrt(1-s*s)],complex)
        return x, f0sq
    def read(x,E):
        return np.array([4*math.sqrt(3)/7*np.vdot(x,X@x).real,(E/2)*np.vdot(x,Y@x).real])
    def f(E,t):
        x,density=initial(E)
        U=(V*np.exp(-1j*E*t*lam))@V.conj().T
        a,b=U@x,U@(J@x)
        obs=read(a,E)-read(b,E)
        fprod=density*eval_chebyu(M,E/2)
        predicted=np.array([4*math.sqrt(3)/7*epsilon*h*float(p2)*phi*fprod*np.sin(2*r*E*t),
          -epsilon*h*d*float(p2)*phi*E*fprod*np.sin(r*E*t)**2])
        return np.r_[density*obs,predicted]
    # Compare matrices and integral formulas componentwise, before and after integration.
    for t in times:
        for E in np.linspace(.035,1.965,23):
            a=f(E,t)
            err=np.max(np.abs(a[:2]-a[2:]))
            assert err<2e-15, (M,E,t,err)
            maxerr=max(maxerr,float(err));count+=2
        a,_=quad_vec(lambda E:f(E,t),0,2,epsabs=1e-12,epsrel=1e-10)
        err=float(np.max(np.abs(a[:2]-a[2:])))
        assert err<2e-13,(M,t,err)
        maxerr=max(maxerr,err);count+=2
    # The actual even-return geometry makes m_b and c_b real.
    # Check joint spectral weights at each E, including degenerate sectors.
    rate_projectors=[]
    for rate in sorted(set(np.round(lam,12))):
        box=V[:,np.isclose(lam,rate,rtol=0,atol=1e-10)]
        rate_projectors.append(box@box.conj().T)
    for E in np.linspace(.035,1.965,23):
        x,_=initial(E)
        y=J@x
        for P in rate_projectors:
            val=np.linalg.norm(P@x)**2
            alt=np.linalg.norm(P@y)**2
            err=abs(val-alt)
            assert err<2e-15,(M,E,err)
            maxerr=max(maxerr,float(err));count+=1
    # Counterexample if the return coefficient is imaginary instead of real.
    z=np.array([0,0,1,1j,0],complex)/math.sqrt(2)
    assert max(abs(np.linalg.norm(P@z)**2-np.linalg.norm(P@(J@z))**2) for P in rate_projectors)>0.1
    count+=1
    # Rate pinching on full matrices, not time extrapolation.
    # Degenerate rates must be included as whole blocks.
    Lpin=np.zeros((5,5),complex)
    for rate in sorted(set(np.round(lam,12))):
        box=V[:,np.isclose(lam,rate,rtol=0,atol=1e-10)]
        P=box@box.conj().T
        Lpin+=P@Y@P
    def pin(E):
        x,density=initial(E);y=J@x
        return density*(E/2)*(np.vdot(x,Lpin@x)-np.vdot(y,Lpin@y)).real
    val,est=quad_vec(pin,0,2,epsabs=1e-13,epsrel=1e-10)
    expected=epsilon*4*h*d*float(p2)/(math.pi*(M-1)*(M+3))
    err=abs(float(val)-expected)
    assert err<2e-14,(M,val,expected)
    maxerr=max(maxerr,err);count+=1
    # Exact first derivative computed by commutator on the independent matrix.
    def slope(E):
        x,density=initial(E);y=J@x
        dX=1j*E*(B@X-X@B)*4*math.sqrt(3)/7
        return density*(np.vdot(x,dX@x)-np.vdot(y,dX@y)).real
    val,est=quad_vec(slope,0,2,epsabs=1e-13,epsrel=1e-10)
    expected_slope=-epsilon*64*math.sqrt(3)*eta*float(p2)/(7*math.pi*(M-1)*(M+3))
    err=abs(float(val)-expected_slope)
    assert err<2e-14,(M,val,expected_slope)
    maxerr=max(maxerr,err);count+=1
    # Spectrum and positivity; time-independent comparison sign ambiguity.
    assert min(lam)>0
    assert np.max(np.abs(np.sort(lam)-np.sort([1-r,1+r,1-r,1+r,1-delta])))<1e-13
    count+=2
    return dict(M=M,labels=labels,epsilon=epsilon,eta=eta,p2=str(p2),slope=expected_slope,
                pinched_weighted_Y_difference=expected,checks=count,max_abs_error=maxerr)

def main():
    moment_checks=0
    for M in range(2,102,2):
        exact=exact_e_f0_fM_times_pi(M)
        expected=Q(-8*(-1)**(M//2),(M-1)*(M+3))
        assert exact==expected,(M,exact,expected)
        moment_checks+=1
    cases=[case(M,labels,e,eta,[-3.,0.,.05,.5,2.,5.,12.,31.])
           for M,labels in rows for e in epsilon_values for eta in eta_values]
    # Sign reversal and asymptotic coefficient for the simplest case:
    # quadrature is independent of the exact rational moment check.
    M=2;r=math.sqrt(2)/7
    f=lambda E:math.sqrt(max(0,4-E*E))/math.pi*float(eval_chebyu(M,E/2))
    from scipy.integrate import quad
    ratios=[]
    for t in [.1,10.,30.,100.,300.,1000.]:
        alpha=2*r*t
        z,_=quad(f,0,2,weight='sin',wvar=alpha,epsabs=1e-12,limit=500)
        ratios.append(dict(t=t,scaled_alpha_sine=alpha*z,expected_limit=-2/math.pi))
    assert ratios[0]['scaled_alpha_sine']>0 and ratios[-1]['scaled_alpha_sine']<0
    assert abs(ratios[-1]['scaled_alpha_sine']+2/math.pi)<0.15
    output=dict(python=platform.python_version(),numpy=np.__version__,exact_rational_integrals=moment_checks,
        matrix_numerical_checks=sum(c['checks'] for c in cases),cases=cases,asymptotic_sine_control=ratios,
        max_abs_matrix_integral_error=max(c['max_abs_error'] for c in cases),
        qualification='Finite arithmetic and numerical checks of classical comparison matrices; not Lean, not native execution or physical measurement.')
    print(json.dumps(output,indent=2))
if __name__=='__main__':
    main()
