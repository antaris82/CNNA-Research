"""Finite arithmetic counterchecks. No Lean proof claim."""
from math import asin, sqrt, cos, sin, log1p, expm1, pi
import cmath
from fractions import Fraction

def binary_check(n=3072):
    # z = (x+i sqrt(7)y)/d.  j-th energy increment is 1/2 + xy sqrt(7)/d².
    def ge(a,b):
        if a>=0 and b>=0: return True
        if a<=0 and b<=0: return False
        return a*a>=7*b*b if a>0 else 7*b*b>=a*a
    x,y,d=1,0,1
    resets={1:[],7:[]}
    carried={1:0,7:0}
    cumulative=0
    for j in range(n):
        assert x*x+7*y*y==d*d
        v=x*y
        cumulative+=v
        for seed in (1,7):
            a=(seed-4)*d*d
            l=ge(a,8*v)
            r=ge(-a,-8*v)
            assert l+r==1
            resets[seed].append(l)
            a=(seed+4*(j+1)-8*(carried[seed]+1))*d*d
            b=8*cumulative
            assert ge(a,b)+ge(-a,-b)==1
            carried[seed]+=int(ge(a,b))
            a=(seed+4*(j+1)-8*carried[seed])*d*d
            assert ge(a,b) and ge(8*d*d-a,-b)
        x,y,d=-3*x-7*y,x-3*y,4*d
        cumulative*=16
    assert all(sum(resets[1][k:k+3])<=1 and sum(resets[7][k:k+3])>=2 for k in range(n-2))
    print("ticks",n,"counts (seed eighths, carry, reset)",[(k,carried[k],sum(resets[k])) for k in (1,7)])

def rotation_check():
    print('P   P²(1-r)   P² delta   mass(P)   left(P³)   right(P³)')
    for p in (3,4,8,16,32,128,1024,32768,1048576):
        l=Fraction(p-1,p**3)
        mass=1-(1-8*l*(1-l))**2
        q=float(mass)
        delta=4*(asin(1/p)-asin(sqrt(float(Fraction(p-2,p**3)))))
        z=complex(cos(delta),sin(delta))
        # Direct rotation matrices use cos(2a)=1-2l and sin(2a)=2 sqrt(l(1-l)).
        def step(g):
            return complex(1-2*g,2*sqrt(g*(1-g)))
        analytic=(step(1/p**2)*step((p-2)/p**3).conjugate())**2
        assert abs(z-analytic)<2e-15
        h=log1p(-q)
        v=q/complex(q+2*(1-q)*sin(delta)**2,-(1-q)*sin(2*delta))
        N=p**3
        v*=1-cmath.exp(N*complex(h,2*delta))
        W=-expm1(N*h)
        left,right=(W+v.imag)/2,(W-v.imag)/2
        assert abs(left+right-W)<2e-15
        if p<=32:
            # Accumulate original emitted, squared quadratures in real coordinates.
            X,Y=1.0,0.0
            L=R=0.0
            a=sqrt(1-q)
            for _ in range(N):
                L+=q*(X+Y)**2/2
                R+=q*(X-Y)**2/2
                X,Y=a*(analytic.real*X-analytic.imag*Y),a*(analytic.imag*X+analytic.real*Y)
            assert max(abs(L-left),abs(R-right))<1e-11
        if p>=16: assert left>.5 and right>.25 and max(left,right)<.75
        print(p,*(f'{x:.10f}' for x in (p*p*q,p*p*delta,-expm1(p*h),left,right)))
    assert abs(left-.7)<1e-6 and abs(right-.3)<1e-6

def phase_control():
    a=1/sqrt(2)
    w=lambda q:(q.real+q.imag)**2/2
    table=[[round(w(z*u.conjugate())) for u in (1,1j)] for z in (complex(a,a),complex(a,-a))]
    assert table==[[1,0],[0,1]]
    print('two-phase test',table)
    # Strictly positive tail and matched phase at nonzero rotation.
    for p in [3,4,8,16,32]:
        g=(p-1)/p**3
        r=(1-8*g*(1-g))**2
        z=cmath.exp(4j*(asin(1/p)-asin(sqrt((p-2)/p**3))))
        D=1-r*z*z
        u=cmath.sqrt(D/abs(D))
        assert abs((u*u*(1-r)/D).imag)<1e-14
        assert abs((1-r)/D)<1
        L=R=0.0
        for k in range(2*p*p):
            L+=(1-r)*r**k*w(u*z**k)
            R+=(1-r)*r**k*w((u*z**k).conjugate())
            if r**(k+1)>1e-9: assert max(L,R)<.5
    print('matched preparation check PASS')

if __name__=='__main__':
    binary_check()
    rotation_check()
    phase_control()
