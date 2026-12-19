"""Finite numerical controls for the analytical SPECTRAL.md, Python stdlib only.

The phase integral uses composite Simpson quadrature, not a Lean certificate.
The ancestry sequences are (from the prepared edge backwards) eventually zero,
as in the axis-zero primitive Omega graph. The tail truncation has exact bound
(7/36)^N; integration error is monitored by mesh doubling.
"""
import cmath
from fractions import Fraction
import math


def weight2(j):
    if j in (0, 1):
        return Fraction(1, 8)
    return Fraction(2*j*j-1, j*j*(j+1)**2)


def masses(prefix, n=32):
    left = Fraction(1)
    ps = []
    for k in range(n):
        w = weight2(prefix[k] if k < len(prefix) else 0)
        ps.append(left*(1-w))
        left *= w
    assert sum(ps) + left == 1
    assert left <= Fraction(7, 36)**n
    return ps, left


def constants(prefix):
    ps, left = masses(prefix)
    # c_n*pi/2 exact. Its omitted sum is between 4/5 * left and 4/3 * left.
    exact = sum(p*(1+Fraction((-1)**n, 2*n+3)) for n,p in enumerate(ps))
    low = exact + left*Fraction(4,5)
    high = exact + left*Fraction(4,3)
    assert Fraction(332,270) <= low <= high <= Fraction(4,3)
    c = float(2*exact)/math.pi
    aa = 2/math.pi*sum(float(p) for p in ps[::2])
    bb = 1/math.sqrt(math.pi)*sum(float(p)*(n+1)*(n+2) for n,p in enumerate(ps))
    return ps, c, aa, bb


def simpson(ps, time, intervals):
    assert intervals%2 == 0
    af = complex(0); bf = complex(0); ah = complex(0); bh = complex(0)
    d = math.pi/(2*intervals)
    # Chebyshev sine recurrence to compute both integrands in one loop.
    for j in range(intervals+1):
        x = j*d
        cs = math.cos(x)
        s, nxt = math.sin(x), math.sin(2*x)
        e = 2*cs
        p2 = 0.0; pcross = 0.0
        for p in ps:
            p2 += p*s*s
            pcross += p*s*nxt
            s,nxt = nxt,2*cs*nxt-s
        f = cmath.exp(-1j*e*time)
        m = 1 if j in (0,intervals) else (4 if j%2 else 2)
        af += m*p2*f
        bf += m*pcross*f
        ah += m*p2*f*e
        bh += m*pcross*f*e
    scale = 4/math.pi*d/3
    return scale*af,1j*scale*bf,-1j*scale*ah,scale*bh


def check_rates():
    # Parent on the zero spine. Compare its two actual children with j=0 and j=2.
    rates=[]
    for p in ([], [2], [4,2,1]):
        ps,c,aa,bb=constants(p)
        ps=list(map(float,ps))
        a,b,ap,bp=simpson(ps,0,2048)
        computed=1/(b.imag)+ap.imag
        bound=3*math.pi/8-math.sqrt(43)/6
        expected=1/c-c-float(weight2(p[0] if p else 0))*constants(p[1:])[1]
        assert abs(a-1)<1e-10
        assert abs(b-1j*c)<1e-10
        assert abs(bp-1)<1e-10
        assert abs(computed-expected)<1e-10 and computed>=bound
        rates.append(expected)
        print(f"ancestry {p or [0]} followed by zeros: c={c:.9f}, initial positive lag={expected:.9f}")
    # Differences are small but resolved by the independent integral at t=0.
    assert abs(rates[0]-rates[1])>1e-4


def check_endpoints():
    for prefix in ([],[2],[4,2,1]):
        ps,c,aa,bb=constants(prefix)
        ps=list(map(float,ps))
        for t in (64,256,1024):
            n=int(64*t)
            a,b,ap,bp=simpson(ps,t,n)
            ar,br,apr,bpr=simpson(ps,t,2*n)
            # Quadrature consistency is approximate and absolute.
            assert max(abs(a-ar),abs(b-br),abs(ap-apr),abs(bp-bpr))<2e-8
            phase_error=cmath.phase(b/a*cmath.exp(1j*(2*t+math.pi/4)))
            derivative=(bp/b-ap/a).imag
            ae=abs(a/(-1j*aa/t)-1)
            be=abs(b/(1j*bb*cmath.exp(1j*(3*math.pi/4-2*t))/t**1.5)-1)
            ce=abs(abs(a*b)/(aa*bb*t**-2.5)-1)
            assert all(math.isfinite(x) for x in (ae,be,ce,phase_error,derivative))
            # Loose bounded-asymptotic-error controls, no fitted constants.
            # A and B have different leading endpoint orders, so each scaled
            # complex amplitude, their phase, derivative and magnitude are tested.
            assert max(ae,be,ce,abs(phase_error),abs(derivative+2))*math.sqrt(t)<8
            print(f"ancestry={prefix or [0]}, t={t}: Aerr={ae:.6g}, Berr={be:.6g}, CorrErr={ce:.6g}, "
                  f"phase error={phase_error:.6g}, phase derivative={derivative:.7f}")


if __name__=="__main__":
    assert sum(weight2(j) for j in range(32))==Fraction(31,32)**2
    check_rates()
    check_endpoints()
    print("PASS: three ancestry patterns, initial and late phase checks at nine times, mesh doubling")
