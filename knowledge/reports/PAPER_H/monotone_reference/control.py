import json
import math
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import eval_chebyu, sici
from scipy.optimize import brentq
from scipy.integrate import solve_ivp
from scipy.linalg import expm


def f(n, e):
    return np.maximum(0, 4-e*e)**.25 / np.sqrt(np.pi) * eval_chebyu(n, e/2)


def weight2(j):
    if j < 2:
        return 1/8
    return (2*j*j-1)/(j*j*(j+1)**2)


def ancestry(labels):
    out, product = [], 1.0
    for j in labels:
        w = weight2(j)
        out.append(product*(1-w))
        product *= w
    return np.array(out), product


def checks():
    z, w = leggauss(256)
    e, we = z+1, w
    d, wd = e, we
    n = 12
    fs = np.array([f(i,e) for i in range(n)])
    io = []
    for gap in d:
        eg = (z+1)*(2-gap)/2
        wg = w*(2-gap)/2
        io.append([np.dot(wg, f(i,eg)*f(i,eg+gap)) for i in range(n)])
    io = np.asarray(io)
    results = []
    errors = []
    symmetry = []
    slopes = []
    times = (0., .25, .75, 1., 3., 8.)
    for lab in ([0]*n,[2]*n,[7,0,2,1]*3):
        mass, tail = ancestry(lab)
        assert tail < 1e-7
        def density(s):
            ph = np.exp(1j*e*s)
            a = (fs @ (we*ph))/np.sqrt(2*np.pi)
            return np.dot(mass, abs(a)**2)
        def local_read(t):
            ss=(z+1)*t/2
            return .5 + t/2*np.dot(w, [density(s) for s in ss])
        c = io @ mass
        for t in times:
            q = local_read(t)
            q2 = .5 + np.dot(wd,np.sin(d*t)/d*c)/np.pi
            error=abs(q-q2)
            errors.append(error)
            symmetry.append(abs(density(t)-density(-t)))
            results.append([t,float(q),float(q2),float(error)])
        for s in np.linspace(-1,1,41):
            slopes.append(density(s))
    assert max(errors)<2e-5
    assert max(symmetry)<1e-12
    assert min(slopes)>29/(288*np.pi**2)
    a=.2
    flat=[]
    E=(z+1)*a/2
    for s in (0.,1.,3.,15.):
        num=abs(np.dot(w*a/2,np.exp(1j*E*s))/np.sqrt(2*np.pi*a))**2
        exact=a/(2*np.pi)*np.sinc(a*s/(2*np.pi))**2
        flat.append(abs(num-exact))
    assert max(flat)<1e-14
    rec=[]
    for c in (.25,1.,2.):
        for t in np.linspace(0,np.pi/(2*c),21):
            r=np.sin(c*t)**2
            rec.append(abs(np.arcsin(np.sqrt(r))-c*t))
    assert max(rec)<2e-8
    threshold=[]
    for gamma in (.2,.5,.75):
        expected=1/(gamma*(1-gamma))
        for delta in (1e-2,1e-3,1e-4):
            x=np.sqrt([gamma+delta,1-gamma-delta])
            y=np.sqrt([gamma-delta,1-gamma+delta])
            direct=(x-y)@(x-y)
            stable=(2*delta/(x[0]+y[0]))**2+(2*delta/(x[1]+y[1]))**2
            assert abs(direct-stable)<1e-15
            if delta==1e-4:
                assert abs(direct/delta**2-expected)<1e-5
            threshold.append(abs(direct-stable))
    # Hypothetical scalar feedback, using the explicit flat band read only.
    width=.5; theta=.8
    def F(t):
        u=width*t
        if abs(u)<1e-8: return .5+u/(2*np.pi)
        return .5+(sici(u)[0]-2*np.sin(u/2)**2/u)/np.pi
    star=brentq(lambda t:F(t)-theta,0,100)
    ts=np.linspace(0,40,81)
    sol=solve_ivp(lambda s,y:[max(0.,theta-F(y[0]))],(0,40),[0.],t_eval=ts,atol=1e-11,rtol=1e-10)
    assert sol.success
    dist=star-sol.y[0]
    assert np.all(dist>0)
    assert np.all(dist>=star*np.exp(-ts/np.pi)-1e-9)
    # Direct matrix exponential versus the regenerated gap formula.
    X=np.array([[0,1],[1,0]],complex); Z=np.diag([1,-1]); I=np.eye(2)
    L=np.array([[0,1],[0,0]],complex); G=L-L.conj().T
    V=(I+G)/np.sqrt(2); orig=np.array([1.,0.],complex)
    regen=[]
    for E in (0.,.2,.9):
        H=(E+.5)*I-Z/2; Hp=V@H@V.conj().T
        assert np.linalg.norm(Hp-((E+.5)*I+X/2))<1e-14
        assert min(np.linalg.eigvalsh(Hp))>=-1e-13
        Hc=(H+Hp)/2
        for t in (0.,1.,np.pi/2,np.pi*np.sqrt(2),2*np.pi*np.sqrt(2),8.):
            a=expm(-1j*t*Hp)@orig; b=expm(-1j*t*Hc)@orig
            phi=t/np.sqrt(2)
            regen.append(abs(np.vdot(a,L@a)+1j*np.sin(t)/2))
            regen.append(abs(np.vdot(b,L@b)+(1-np.cos(phi))/4+1j*np.sin(phi)/(2*np.sqrt(2))))
            regen.append(abs(np.vdot(b,(X-Z)@b)+1))
    assert max(regen)<1e-13
    return dict(edge_gap_integration_tests=len(results), max_gap_cross_error=max(errors),
                max_evenness_error=max(symmetry), min_edge_density_near_zero=min(slopes),
                analytic_lower_bound=29/(288*np.pi**2), flat_narrow_band_tests=len(flat),
                max_flat_error=max(flat), two_axis_saturating_tests=len(rec),
                max_angle_error=max(rec), threshold_margin_tests=len(threshold), max_threshold_formula_error=max(threshold),
                scalar_feedback_samples=len(ts), scalar_feedback_equilibrium=float(star),
                scalar_feedback_final_distance=float(dist[-1]), coupled_tests=len(regen), max_coupled_error=max(regen), results=results,
                limitations="Finite quadrature only, truncated ancestry and comparison rotation, no actual native instrument or event law.")


if __name__=="__main__":
    print(json.dumps(checks(),indent=2))
