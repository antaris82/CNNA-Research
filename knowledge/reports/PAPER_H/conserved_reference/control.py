#!/usr/bin/env python3
"""Finite controls for the analytic supplement; no native word or Lean execution."""
from fractions import Fraction as F
import itertools, json, math, sys
import numpy as np
import scipy
from scipy.integrate import quad
from scipy.sparse import csr_matrix
import sympy as sp

results = {}

def check(x, message):
    if not x:
        raise AssertionError(message)

def exact_controls():
    # Exact admitted weights and the finite tail bucket, not infinite arithmetic.
    rational = 0
    def rho(q): return 1-F(1,q)
    for q in range(2,65):
        weights = [F(1,8), F(1,8)] + [rho(j+1)**2-rho(j)**2 for j in range(2,q)]
        tail = 1-rho(q)**2
        check(all(w>0 for w in weights+[tail]), ('weight',q)); rational += 1
        check(sum(weights)+tail==1, ('sum',q)); rational += 1
        check((1-weights[0])==F(7,8) and -weights[0]/(1-weights[0])==F(-1,7), ('overlap',q)); rational += 1
    c=sp.Rational(-1,7); s=sp.sqrt(1-c*c)
    X=sp.Matrix([[0,1],[1,0]]); Z=sp.diag(1,-1); I=sp.eye(2)
    g0=sp.Matrix([1,0]); g1=sp.Matrix([c,s]); pp=(g0+g1)/sp.sqrt(2*(1+c)); pm=(g0-g1)/sp.sqrt(2*(1-c))
    P0=g0*g0.T; P1=g1*g1.T; B=P0+P1; Pp=pp*pp.T; Pm=pm*pm.T
    tests=[B-I-c*s*X-c*c*Z, B-I-(Pm-Pp)/7, B*pp-sp.Rational(6,7)*pp,
           B*pm-sp.Rational(8,7)*pm, Pp+Pm-I, Pp*Pm, pp.T*pm,
           (P0*P1-P1*P0).T*(P0*P1-P1*P0)-c*c*s*s*I,
           sp.Matrix([sp.Rational(7,8)*c*s/2+sp.sqrt(3)/28]),
           sp.Matrix([sp.Rational(7,8)*s*s/2-sp.Rational(3,7)]),
           sp.Matrix([4*sp.sqrt(sp.Rational(1,1024))-sp.Rational(1,8)]),
           sp.Matrix([sp.Rational(6,7)*sp.Rational(29,36)/8-sp.Rational(29,336)])]
    for i,T in enumerate(tests): check(all(sp.simplify(e)==0 for e in T), ('symbolic',i))
    E=sp.symbols('E', nonnegative=True)
    integ=sp.integrate(E*sp.sqrt(4-E**2)/sp.pi,(E,0,2))
    check(sp.simplify(integ-8/(3*sp.pi))==0,'ancestor profile integral')
    check(sp.simplify(integ/(4*sp.sqrt(2))-sp.sqrt(2)/(3*sp.pi))==0,'ancestor read magnitude')
    results['exact']={'rational_weight_checks':rational,'symbolic_matrix_and_scalar_checks':len(tests)+2,
                      'sibling_overlap':'-1/7','old_H_squared_cross':'1/8','equal_error_lower_bound':'1/1024'}


def row_controls():
    c=-1/7.; s=math.sqrt(1-c*c); g0=np.array([1.,0.]); g1=np.array([c,s]); B=np.outer(g0,g0)+np.outer(g1,g1)
    vals,vecs=np.linalg.eigh(B)
    ep=0.; normerr=0.; energy=0.; count=0
    for e,t,initial in itertools.product(np.linspace(.013,1.987,13),[-27.,-1.,0.,.04,1.,11.,75.],(g0,g1)):
        U=(vecs*np.exp(-1j*e*t*vals))@vecs.T
        y=U@initial
        # Direct 2x2 diagonalization against independent exponential formula.
        theta=abs(c)*e*t; nx=math.copysign(s,c); nz=abs(c)
        formula=np.exp(-1j*e*t)*(np.cos(theta)*np.eye(2)-1j*np.sin(theta)*np.array([[nz,nx],[nx,-nz]]))@initial
        ep=max(ep,float(np.max(np.abs(y-formula))))
        normerr=max(normerr,abs(float(np.vdot(y,y).real)-1))
        energy=max(energy,abs(float(e*np.vdot(y,y).real)-e))
        count+=1
    check(ep<1e-12 and normerr<1e-12 and energy<1e-12,'row comparison')
    # Use continuous quadrature on the actual n=0 Wold profile; no discretized recurrence is called a limit.
    def p(e): return np.sqrt(max(0.,4-e*e))/np.pi
    def char(t):
        rate=2*t/7
        return complex(quad(p,0,2,weight='cos',wvar=rate,epsabs=2e-11)[0],quad(p,0,2,weight='sin',wvar=rate,epsabs=2e-11)[0])
    out=[]; direct_err=0
    for t in (0.,.5,4.,16.,64.,256.,1024.):
        q=char(t)
        for idx,g in enumerate((g0,g1)):
            # Independently integrate diagonalized matrix read at moderate times.
            if t<=16:
                def f(e):
                    y=(vecs*np.exp(-1j*e*t*vals))@vecs.T@g
                    return p(e)*np.conj(y[0])*y[1]
                direct=quad(lambda e:f(e).real,0,2,epsabs=2e-10)[0]+1j*quad(lambda e:f(e).imag,0,2,epsabs=2e-10)[0]
            # Bloch decomposition: x_z0 vs x_z1, x_x0 vs x_x1; rotation about n.
            n=np.array([math.copysign(s,c),0,abs(c)]); r=np.array([2*g[0]*g[1],0.,g[0]**2-g[1]**2]); par=n*np.dot(n,r)
            b=par+(r-par)*q.real+np.cross(n,r)*q.imag
            # r_y = 2 Im(conj a b), usual Pauli Y orientation.
            analytic=(b[0]+1j*b[1])/2
            if t<=16: direct_err=max(direct_err,abs(direct-analytic))
            v=7/8*analytic
            out.append({'t':t,'edge':idx,'C_rel':[v.real,v.imag],'distance_to_claimed_limit':abs(v+math.sqrt(3)/28)})
    check(direct_err<5e-10,'quadrature matrix/analytic agreement')
    check(max(z['distance_to_claimed_limit'] for z in out if z['t']==1024)<.002,'large t sanity only')
    # Fixed positive B old gap factors: cancellation vs truly absent support, periodicity.
    rng=np.random.default_rng(20261219); period_error=0.; period_checks=0
    bs=np.array([6/7,1,8/7])
    for _ in range(30):
        t=rng.uniform(-50,50); d=rng.uniform(.1,2.); coeffs=rng.normal(size=3)+1j*rng.normal(size=3)
        period_error=max(period_error,abs(np.dot(np.exp(-1j*t*d*bs),coeffs)-np.dot(np.exp(-1j*(t+14*np.pi/d)*d*bs),coeffs))); period_checks+=1
    check(period_error<2e-12,'old gap periodicity')
    # sample fixed monotone read derivatives for n=0 actual edge component, not a proof of monotonicity.
    samples=[]
    for t in np.linspace(-7/8,7/8,15):
        der=0.
        for b,weight in [(6/7,3/8),(8/7,1/2)]:
            def amp(e): return (max(0.,4-e*e)**.25)/(np.pi**.5)
            z=(quad(amp,0,2,weight='cos',wvar=-b*t,epsabs=1e-11)[0]+1j*quad(amp,0,2,weight='sin',wvar=-b*t,epsabs=1e-11)[0])/math.sqrt(2*np.pi)
            der+=b*weight*abs(z)**2
        check(der>=29/(336*np.pi**2),('slope lower',t))
        samples.append(float(der))
    # Conditional old-group factors: exact finite two-level matrices, Trotter only.
    P0=np.outer(g0,g0); P1=np.outer(g1,g1); trotter=[]; order_check=0.
    for e,t in [(0.23,1.3),(1.0,2.1),(1.87,4.0)]:
        exact=(vecs*np.exp(-1j*e*t*vals))@vecs.T
        errs=[]
        for n in (16,64,256,1024):
            v0=np.eye(2)+(np.exp(-1j*e*t/n)-1)*P0
            v1=np.eye(2)+(np.exp(-1j*e*t/n)-1)*P1
            err=float(np.linalg.norm(np.linalg.matrix_power(v1@v0,n)-exact,2))
            order_check=max(order_check,float(np.linalg.norm(v1@v0-v0@v1,2))); errs.append(err)
        check(all(a>b for a,b in zip(errs,errs[1:])) and errs[-1]<.004,'conditional Trotter control')
        trotter.append({'E':e,'t':t,'n':[16,64,256,1024],'errors':errs})
    check(order_check>0.001,'noncommuting conditional control')
    results['conditional_group']={'matrix_product_checks':12,'cases':trotter,'max_finite_order_difference':order_check}
    results['row_controls']={'matrix_orbit_comparisons':count,'max_formula_error':ep,'max_norm_error':normerr,'max_energy_error':energy,
                  'matrix_quadrature_comparisons':8,'max_quadrature_error':direct_err,'continuous_quadrature_samples':out,
                  'period_checks':period_checks,'period_max_error':period_error,'slope_samples':len(samples),'slope_min_sample':min(samples),
                  'note':'Continuous quadrature finite-time controls only; the RL lemma proves the limit.'}


def tree(width,depth):
    nodes=[()]+[p for d in range(1,depth+1) for p in itertools.product(range(width),repeat=d)]
    ix={p:i for i,p in enumerate(nodes)}
    q=width-1
    sq=[F(1,8),F(1,8)]+[(1-F(1,j+1))**2-(1-F(1,j))**2 for j in range(2,q)]
    sq.append(1-sum(sq)); ws=np.sqrt(np.array(sq,float))
    row=[]; col=[]; vals=[]
    for p in nodes:
        if len(p)<depth:
            for j,w in enumerate(ws): row.append(ix[p+(j,)]); col.append(ix[p]);vals.append(w)
    S=csr_matrix((vals,(row,col)),shape=(len(nodes),len(nodes)))
    return nodes,ix,ws,S,S-S.T


def cone_controls():
    # Finite depth test only. Last column is a tail bucket for all omitted labels.
    nodes,ix,w,S,K=tree(5,4); N=len(nodes); eye=np.eye(N)
    def P(a,q):
        cols=[]
        # Finite-depth restrictions of the balanced sector drop columns. QR obtains
        # the orthogonal projection onto their finite span, not the native infinite P.
        for center in nodes:
            if len(center)<len(a) or center[:len(a)]!=a or any(j>=q for j in center[len(a):]) or len(center)>=4: continue
            for i in range(q-1):
                v=np.zeros(N)
                for path in nodes:
                    if len(path)<=len(center) or path[:len(center)]!=center: continue
                    suffix=path[len(center):]
                    if any(j>=q for j in suffix): continue
                    A=(1 if suffix[0]==i else 0)-(1 if suffix[0]==q-1 else 0)
                    v[ix[path]]=-(1-1/q)*q**(-(len(suffix)-1))*A
                cols.append(v)
        if not cols: return np.zeros((N,0))
        Q,_=np.linalg.qr(np.column_stack(cols),mode='reduced')
        return Q
    def turn(a,q,r):
        D=P(a,q); E=np.column_stack([P(a+(j,),r) for j in range(q)])
        def f(v):
            y=2*E@(E.T@v)-v
            return 2*D@(D.T@y)-y
        return f
    turns=[turn((),2,3),turn((0,),2,3),turn((),3,4)]
    W=lambda x:turns[2](turns[1](turns[0](x)))
    defect=0.; fixed=0.; identity=0.; nontrivial=0; tests=0
    for j in range(4):
        e=eye[ix[(j,)]]; f=eye[ix[(j,4)]]; kw=K@e; S2=S@(S@f)
        identity=max(identity,float(np.linalg.norm(K@(K@f)-(S2-f-w[4]*kw))))
        fixed=max(fixed,float(np.linalg.norm(W(f)-f)),float(np.linalg.norm(W(S2)-S2)))
        comm=W(K@(K@f))-K@(K@W(f)); right=-w[4]*(W(kw)-kw)
        defect=max(defect,float(np.linalg.norm(comm-right))); nontrivial+=int(np.linalg.norm(right)>1e-5);tests+=1
    check(max(defect,fixed,identity)<1e-10 and nontrivial>0,'fresh cone finite control')
    results['fresh_cone']={'finite_depth':4,'dimension':N,'witnesses':tests,'nonzero_witnesses':nontrivial,'max_omission_error':fixed,
        'max_K2_identity_error':identity,'max_commutator_error':defect,
        'note':'finite-depth truncated harmonic-span projections and lumped weight tail; not actual native execution'}


def record_controls():
    nodes,ix,w,S,K=tree(5,2); H2=-(K@K).toarray(); e0=np.eye(len(nodes))[:,ix[(0,)]]; e1=np.eye(len(nodes))[:,ix[(1,)]]
    check(abs(e0@H2@e1-1/8)<1e-14,'sibling cross finite')
    vals,U=np.linalg.eigh(H2); H=np.sqrt(np.maximum(vals,0.)); a0=U.T@e0; a1=U.T@e1
    rng=np.random.default_rng(288291); min_slack=1e9; count=0
    for _ in range(100):
        # any energy-commuting diagonal phase and H-reducing coordinate partition in this eigenframe.
        w=np.exp(1j*rng.normal(size=H.shape)); mask=rng.random(H.shape)>.5
        y0=w*a0; y1=w*a1
        eps0=np.sum(abs(y0[~mask])**2); eps1=np.sum(abs(y1[mask])**2)
        bound=2*(math.sqrt(eps0)+math.sqrt(eps1)); cross=abs(np.vdot(y0,(vals-2)*y1))
        check(abs(cross-1/8)<1e-13,'energy cross invariant'); min_slack=min(min_slack,bound-cross); count+=1
    check(min_slack>0,'record bound')
    integ=quad(lambda e:e*np.sqrt(max(0,4-e*e))/np.pi,0,2,epsabs=1e-12)[0]
    check(abs(integ-8/(3*np.pi))<1e-11,'ancestor spectral integral')
    # Cross-ladder phases under equal rate vs different rates (negative control).
    same_err=0.; diff_change=0.
    for E,t in itertools.product(np.linspace(.1,1.9,10),[0.,.1,.5,2.,5.]):
        a=(1/np.sqrt(2))*np.exp(-1j*8/7*E*t)
        b=(-1j/4)*np.exp(-1j*8/7*E*t)
        z=np.conj(a)*b
        same_err=max(same_err,abs(z+1j/(4*np.sqrt(2))))
        diff_change=max(diff_change,abs(np.conj(a)*(-1j/4)*np.exp(-1j*6/7*E*t)+1j/(4*np.sqrt(2))))
    check(same_err<1e-14 and diff_change>.01,'same-rate retention and unequal-rate control')
    results['record']={'finite_sibling_H2_cross':float(e0@H2@e1),'conserving_writer_partition_checks':count,
                       'min_tested_inequality_slack':min_slack,'ancestor_integral_error':abs(integ-8/(3*np.pi)),
                       'same_rate_checks':50,'same_rate_max_error':same_err,'different_rate_max_change':diff_change}

if __name__=='__main__':
    exact_controls(); row_controls(); cone_controls(); record_controls()
    results['status']='PASS_FINITE_CONTROLS_ONLY'; results['environment']={'python':sys.version.split()[0],'numpy':np.__version__,'scipy':scipy.__version__,'sympy':sp.__version__}
    print(json.dumps(results,indent=2,sort_keys=True,allow_nan=False))
