"""Numerical check of the signed three-sample filter and the one-period window."""
from math import asin, cos, sin, sqrt, pi, fsum
from joint_clock import check


def parameters(q):
    m = q + 1
    B,C = map(float,check(q,m,m+1))
    sp = (B+sqrt(B*B-4*C))/2
    sm = C/sp
    fast,slow = 2*asin(sqrt(sp/2)),2*asin(sqrt(sm/2))
    mu = 1/(q*q)
    eta = (8*mu*(1-mu)-sm)/(sp-sm)
    return (q-1)/(q+1),eta,fast,slow


def observation(q,s):
    A,eta,fast,slow = parameters(q)
    n = round(s/slow)
    N = round(2*pi/fast)
    def sample(k):
        return 1-A+A*(eta*cos(k*fast)+(1-eta)*cos(k*slow))
    avg = fsum(sample(k) for k in range(n,n+N))/N
    want = 1-A+A*(1-eta)*cos(n*slow)
    bound = A*eta*fast/(4*N*sin(fast/2)) + A*(1-eta)*(N-1)*slow
    if abs(avg-want)>bound+1e-10:
        raise ArithmeticError("window")
    b,c,d = [sample(k)-(1-A) for k in (n,n+1,n+2)]
    isolated = (d-2*cos(fast)*c+b)/(2*(cos(slow)-cos(fast)))
    if abs(isolated-A*(1-eta)*cos((n+1)*slow))>1e-6:
        raise ArithmeticError("isolation")
    return N,avg,abs(avg-cos(s)/2)


if __name__=="__main__":
    print("q N average abs_error_vs_half at slow phase pi")
    for q in (2,3,4,8,16,32,64,128,256,512,1024,2048):
        for s in (0,0.2,pi/2,1.7,pi,2*pi):
            N,a,e = observation(q,s)
            if s==pi:
                print(q,N,f"{a:.8f}",f"{e:.8f}")
    print("72 numerical checks of both filters")
