#!/usr/bin/env python3
"""Finite arithmetic and spectral comparison controls, not actual native execution."""
from fractions import Fraction as F
import itertools, json, math, sys
import numpy as np
import scipy
from scipy.integrate import quad
from scipy.special import eval_chebyu
import sympy as sp

results={}
def ck(x,msg):
    if not x: raise AssertionError(msg)

def w2(k):
    if k<2:return F(1,8)
    return (1-F(1,k+1))**2-(1-F(1,k))**2

def w(k):return math.sqrt(w2(k))
def sig(k):return 1 if k==0 else -1
# Axis-zero rootless coordinate model. Tuple path forward; native side w is reverse.
def step(a,k):
    z,t=a
    return (z+1,()) if not t and k==0 else (z,t+(k,))
def parent(a):
    z,t=a
    return (z,t[:-1]) if t else (z-1,())
def incoming(a):return a[1][-1] if a[1] else 0
def desc(a,ks):
    for k in ks:a=step(a,k)
    return a
def backward(a,n):
    out=[]
    for j in range(n):out.append(incoming(a));a=parent(a)
    return out

def ret(a,even):
    b=a;klist=[];p2=F(1)
    for n in range(1,len(a[1])+3):
        k=incoming(b); klist.append(k);p2*=w2(k);b=parent(b)
        if k<2 and (not even or n%2==0):return b,n,k,p2,klist
    raise AssertionError(('unclosed ancestor',a))

def tau(s,a):
    # Swap the 0/1 cones at s, preserving subsequent labels.
    b=a; rev=[]
    for _ in range(max(0,(a[0]+len(a[1]))-(s[0]+len(s[1])))+1):
        if b==s:
            if not rev or rev[-1]>=2:return a
            seq=list(reversed(rev));seq[0]=1-seq[0];return desc(s,seq)
        rev.append(incoming(b));b=parent(b)
    return a

def exact_return():
    n_mass=0; n_cols=0;n_cov=0;n_ances=0
    for L in range(1,65):
        ck(F(1,4)*sum(F(3,4)**j for j in range(L))==1-F(3,4)**L,('mass',L));n_mass+=1
    for j in range(2,100):
        ck(0<w2(j)<=F(7,36) and w2(j+1)<w2(j),('weight',j));n_mass+=1
    ck(1+F(1,8)*F(8,7)==F(8,7) and F(7,36)*F(8,7)<F(8,7),'discount bound'); n_mass+=1
    roots=[(0,()),(-2,()),(0,(2,)),(0,(1,0)),(2,(3,1))]
    seen={}
    for b in roots:
        for N in (2,4,6):
            seqs=itertools.product(*[[0,1] if j==0 else [2,3] if j%2==0 else range(4) for j in range(N)])
            mass=F(0);count=0
            for ks in seqs:
                a=desc(b,ks); rb,n,k,p2,_=ret(a,True)
                ck((rb,n,k,p2)==(b,N,ks[0],math.prod(w2(k) for k in ks)),('return',a))
                ck(a not in seen or seen[a]==b,('disjoint target',a));seen[a]=b;mass+=p2;count+=1
                # Compare coefficients under actual local swap at the source, target,
                # and each intermediate row. First selected sign flips iff source swap.
                for s in [desc(b,ks[:i]) for i in range(len(ks)+1)]:
                    aa=tau(s,a);bb=tau(s,b); rb2,n2,k2,p22,_=ret(aa,True)
                    ck(rb2==bb and n2==n and p22==p2 and sig(k2)==(-sig(k) if s==b else sig(k)),('swap',s,a));n_cov+=1
            Q=sum(w2(k) for k in range(4));U=Q-F(1,4)
            ck(mass==F(1,4)*Q**(N//2)*U**(N//2-1),('finite enumerated mass',N));n_cols+=count
    for m in range(0,100):
        a=(0,(2,)*m); b,N,k,p2,_=ret(a,False); be,M,ke,pe,_=ret(a,True)
        ck(N==m+1 and M==N+(N%2==1),('first return',m,N,M));n_ances+=1
        ck(p2==w2(0)*w2(2)**m,('depth weights',m));n_ances+=1
    results['exact_return']={'rational_bound_mass_checks':n_mass,'enumerated_path_columns':n_cols,'local_swap_covariance_checks':n_cov,'ancestral_checks':n_ances,'distinct_targets':len(seen)}

def symbolic():
    delta=sp.Rational(1,7); Y=sp.Matrix([[0,-sp.I],[sp.I,0]]); Z=sp.diag(1,-1); I=sp.eye(2)
    count=0
    for eta in [delta,-delta]:
        r=sp.sqrt(delta**2+eta**2);d=delta/r;h=eta/r;B=I+delta*Z+eta*Y
        Eplus=(I+d*Z+h*Y)/2;Eminus=I-Eplus
        tests=[Eplus*Eplus-Eplus,Eminus*Eminus-Eminus,Eplus*Eminus,B*Eplus-(1+r)*Eplus,B*Eminus-(1-r)*Eminus,sp.Matrix([(1+d)/2*(1-d)/2+(1-d)/2*(1+d)/2-h*h/2]),sp.Matrix([sp.Rational(6,7)*h*h/2-sp.Rational(3,14)])]
        for T in tests:ck(all(sp.simplify(e)==0 for e in T),'symbolic pair');count+=1
    # Off-diagonal minus-to-minus transport changes sign under individual swap.
    J=sp.diag(-1,1); X=sp.Matrix([[0,1],[1,0]])
    ck(J*X*J==-X,'local minus sign');count+=1
    ck(sp.Rational(3,14)*sp.Rational(7,288)==sp.Rational(1,192),'limit bound');count+=1
    results['symbolic_checks']=count

def f0sq(E):return math.sqrt(max(0.,4-E*E))/math.pi

def cheb(n,E):return eval_chebyu(n,E/2)

def qcoef(a,n):
    if n==0:return 1.
    ks=backward(a,n);return w(0)*math.prod(w(k) for k in ks[:-1])


def guard():
    maxerr=0.;Imin=1.;out=[]
    for n in range(1,41):
        # Avoid oscillation integration near cusps by split at real zeros.
        pts=[2*math.cos(j*math.pi/(n+1)) for j in range(1,n+1) if 0<2*math.cos(j*math.pi/(n+1))<2]
        Iabs=quad(lambda e:f0sq(e)*abs(cheb(n,e)),0,2,points=sorted(pts),epsabs=2e-10,limit=400)[0]
        lb=2/math.pi*(1+1/(4*(n+1)**2-1));ck(Iabs+1e-10>=lb and Iabs<=1+1e-10,('abs overlap',n,Iabs,lb)); Imin=min(Imin,Iabs)
        J=quad(lambda e:e*f0sq(e)*cheb(n,e),0,2,epsabs=2e-10,limit=200)[0]
        j_expected= -8/math.pi*(-1)**(n//2)/((n-1)*(n+3)) if n%2==0 else (1 if n==1 else 0)
        maxerr=max(maxerr,abs(J-j_expected))
    ck(maxerr<1e-9,('energy moment',maxerr))
    for m in [0,1,2,3,5,8,12]:
        a=(0,(2,)*m);_,N,_,_,_=ret(a,False)
        # 30-term actual ancestry truncation; integrate relative to first selected coefficient.
        ns=[n for n in range(N,N+30) if backward(a,n)[-1]<2];qN=qcoef(a,N);rat=[qcoef(a,n)/qN for n in ns]
        val=quad(lambda e:f0sq(e)*math.sqrt(sum((rr*cheb(n,e))**2 for rr,n in zip(rat,ns))),0,2,epsabs=2e-8,limit=300)[0]
        ck(2/math.pi<val<=math.sqrt(8/7)+1e-8,('guard interval',m,val));out.append({'side_depth':m,'first_selected':N,'q_N':qN,'truncated_gap':qN*val,'upper':math.sqrt(8/7)*qN})
    results['guard']={'energy_moment_checks':40,'max_energy_moment_error':maxerr,'absolute_overlap_checks':40,'min_absolute_sample':Imin,'truncated_actual_chain_checks':out,'note':'finite 30-term ancestor quadrature control, infinite bound is analytic'}


def paired():
    delta=1/7;Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1.,-1.]);beta=math.sqrt(3/8);kap=4*math.sqrt(3)/7
    slope_err=0.;pinch_err=0.;deriv_count=0;pinch_count=0;orbitcheck=0;max_formula_error=0.;output=[]
    rows=[(0,()),(0,(2,)),(0,(2,2)),(0,(2,2,2)),(0,(2,2,2,2)),(0,(3,1,2,3)),(0,(3,0,3,0,2))]
    for a in rows:
        b,M,k,psq,_=ret(a,True);p=math.sqrt(float(psq));s=p*sig(k);ks=backward(a,M)
        # R target at row a_n in same column b iff n is even < M.
        anc_terms=[(0,s*beta)]
        for n in range(2,M,2):
            k_n=ks[n-1];al=beta if k_n<2 else -w(k_n)/math.sqrt(3)
            col=sig(k)*math.prod(w(j) for j in ks[n:]);q_n=qcoef(a,n)
            anc_terms.append((n,col*q_n*(-1)**(n//2)*al))
        for eta,eps,flip in itertools.product((delta,-delta),(1,-1),(1,-1)):
            B=np.eye(2)+delta*Z+eta*Y;vals,vs=np.linalg.eigh(B);P=[np.outer(vs[:,j],np.conj(vs[:,j])) for j in range(2)]
            def components(E):
                v_a=np.array([eps/math.sqrt(2),0.],dtype=complex) # relative to f0
                mb=flip*p*sig(k)*(-1)**(M//2)*cheb(M,E)/math.sqrt(2)
                cb=sum(c*cheb(n,E) for n,c in anc_terms)
                v_b=np.array([mb,cb],dtype=complex);return v_a,v_b,beta-s*cb
            # derivative computed directly from coupled matrix and residual, no slope formula in integrand.
            def deriv(E):
                v_a,v_b,z=components(E);u_a=-1j*E*(B@v_a);u_b=-1j*E*(B@v_b);pd=s*u_b[1]-1j*E*(6/7)*z
                return 2*kap*f0sq(E)*np.real(np.conj(pd)*v_a[0]+beta*u_a[0])
            D=quad(deriv,0,2,epsabs=3e-13,limit=200)[0]
            expected=-flip*eps*32*math.sqrt(3)*eta*float(psq)/(7*math.pi*(M-1)*(M+3))
            slope_err=max(slope_err,abs(D-expected));ck(abs(D-expected)<max(5e-14,abs(expected)*2e-8),('slope',a,eta,eps,flip,D,expected));deriv_count+=1
            def pinching(E):
                v_a,v_b,z=components(E)
                return 2*kap*f0sq(E)*sum(np.real(np.conj(s*(pj@v_b)[1])*(pj@v_a)[0]) for pj in P)
            L=quad(pinching,0,2,epsabs=3e-13,limit=200)[0]
            expected_L=eps*3/14*float(psq)
            pinch_err=max(pinch_err,abs(L-expected_L));ck(abs(L-expected_L)<max(5e-14,abs(expected_L)*3e-8),('pinch',a,eta,eps,flip,L,expected_L));pinch_count+=1
            # Compare explicit analytic rate projectors with direct diagonalized two-level orbit.
            r=math.hypot(delta,eta);projs=[(np.eye(2)-((delta*Z+eta*Y)/r))/2,(np.eye(2)+((delta*Z+eta*Y)/r))/2]
            for E,t in itertools.product((.13,.77,1.9),(0.,.6,5.)):
                a0,b0,z=components(E);U=(vs*np.exp(-1j*E*t*vals))@np.conj(vs.T)
                x=U@a0;y=U@b0
                q1=x[0];pp1=s*y[1]+np.exp(-1j*E*t*6/7)*z
                q2=sum(np.exp(-1j*E*t*v)*(pj@a0)[0] for v,pj in zip([1-r,1+r],projs)); pp2=s*sum(np.exp(-1j*E*t*v)*(pj@b0)[1] for v,pj in zip([1-r,1+r],projs))+np.exp(-1j*E*t*6/7)*z
                max_formula_error=max(max_formula_error,abs(q2-q1),abs(pp2-pp1));orbitcheck+=1
            if eta>0 and eps>0 and flip==1:output.append({'row':str(a),'even_return':M,'p_squared':float(psq),'slope':D,'asymptotic':L})
    ck(max_formula_error<1e-11,('matrix orbits',max_formula_error))
    # Actual large-time oscillatory integrals on spine pair, using decomposed frequency weights.
    a=(0,());_,M,k,psq,_=ret(a,True);p=math.sqrt(float(psq));s=p*sig(k);eta=delta
    B=np.eye(2)+delta*Z+eta*Y;vals,vs=np.linalg.eigh(B);P=[np.outer(vs[:,j],np.conj(vs[:,j])) for j in range(2)]
    def coef(E):
        va=np.array([1/math.sqrt(2),0.],complex); vb=np.array([p*(-1)**(M//2)*cheb(M,E)/math.sqrt(2),s*beta],complex)
        minus=[(pj@va)[0] for pj in P];plus=[s*(pj@vb)[1] for pj in P]+[beta-s*s*beta]
        return minus,plus
    def cross(E,i,j):
        mi,pl=coef(E);return np.conj(pl[j])*mi[i]*f0sq(E)
    times=[]
    for t in (0.,1.,16.,256.,4096.,65536.):
        acc=0.
        for i,j in itertools.product(range(2),range(3)):
            v=float(vals[i]-([*vals,6/7][j])); freq=v*t
            acc+=quad(lambda e:float(cross(e,i,j).real),0,2,weight='cos',wvar=freq,epsabs=5e-12)[0]+quad(lambda e:float(cross(e,i,j).imag),0,2,weight='sin',wvar=freq,epsabs=5e-12)[0]
        L=2*kap*acc;times.append({'t':t,'read':L,'error_to_limit':abs(L-3/896)})
    ck(abs(times[0]['read']-6/7)<1e-11 and times[-1]['error_to_limit']<.00015,'finite time control')
    results['steering']={'derivative_checks':deriv_count,'max_derivative_error':slope_err,'spectral_pinching_checks':pinch_count,'max_pinching_error':pinch_err,'orbit_formula_checks':orbitcheck,'max_orbit_error':max_formula_error,'examples':output,'spine_time_quadrature':times}

if __name__=='__main__':
    exact_return();symbolic();guard();paired();results['status']='PASS_FINITE_CONTROLS_ONLY';results['environment']={'python':sys.version.split()[0],'numpy':np.__version__,'scipy':scipy.__version__,'sympy':sp.__version__};print(json.dumps(results,indent=2,sort_keys=True,allow_nan=False))
