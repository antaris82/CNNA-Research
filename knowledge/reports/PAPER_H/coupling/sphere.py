"""Cross-check normalized mean powers in the native nonorthogonal frame."""
from math import sqrt,sin,cos,asin,acos,log,exp,pi,floor

if not __debug__:
    raise RuntimeError("Enable assertions")


def trial(q):
    r=1-1/q
    P=2*(2-1/q)/q
    s=2*r*sqrt(P/2)
    A=r*r/(1-1/(2*q))
    def advance(x):
        a,b,c,t=x
        k=b+r*c
        l=c+r*b
        return (a+(-P*a+s*k)/2,b+(-s*a-P*k)/2,
                c+(-P*l+s*t)/2,t+(-s*l-P*t)/2)
    def energy(x):
        a,b,c,t=x
        return a*a+(b+c)**2-2*b*c/q+t*t
    def bracket(delta,n):
        d=1+delta*r
        psi=2*asin(1/(2*q)) if delta<0 else acos(r-P/4)
        assert abs(cos(psi)-(r-delta*P/4))<5e-16
        return (cos(n*psi)+delta*P/4*sin(n*psi)/sin(psi),
                -s*sqrt(d)/(2*r)*sin(n*psi)/sin(psi))
    def residual(n):
        en=sum(a*a+b*b for a,b in [bracket(1,n),bracket(-1,n)])/2
        return 1/(1+(q-1)**2*2/(3*q-2)*exp(2*n*log(r))*en)
    last=0
    x=(1.,0.,0.,0.)
    for n in range(1,floor(q*log(q))+6):
        x=advance(x)
        R=(1-A)/(1-A+A*energy(x))
        assert R>last and abs(residual(n)-R)<1e-10,(q,n)
        last=R
    return n,residual


if __name__=="__main__":
    total=sum(trial(q)[0] for q in list(range(2,65))+[128,512,1024])
    print("PASS",total,"direct four-frame steps at 66 widths")
    from math import log1p
    for phase,target in [(0,3/5),(pi,3/7)]:
        for i in [3,4,5]:
            q=round(exp(2*pi*i+phase))
            n=floor(q*log(q)/2)
            a=2*n*asin(1/(2*q))
            J=(1-1/(2*q))/sqrt(1-1/(4*q*q))
            slow=(cos(a)-J*sin(a))**2+(1+J**2)*sin(a)**2
            psi=2*asin(sqrt(1/q-1/(4*q*q)))
            K=(1/q-1/(2*q*q))/sin(psi)
            fast=(cos(n*psi)+K*sin(n*psi))**2+(1+K**2)*sin(n*psi)**2
            R=1/(1+exp(2*n*log1p(-1/q))*(q-1)**2/(3*q-2)*(slow+fast))
            assert abs(R-target)<5/sqrt(q)
        print("PASS large-width phase",round(phase,5),"at q",q,"R",round(R,7))
