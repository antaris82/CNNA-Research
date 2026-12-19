"""Direkter numerischer Vergleich im gesamten Simplexmodell der beteiligten Linien."""
import numpy as np
from math import sqrt,sin,cos,asin,pi
from test_stern import trial
def plane(p,q,m):
    rho=(p-1)/p
    k=q-p
    l=rho*k/(p*(q-1))
    lp=(q-1)*(m-q)/(q*q*(m-1))
    mu=(m-q)/(q*(m-1))
    b=rho/p
    h=sqrt(lp*(1-lp))
    g=lp/((q-1)*(1-lp))
    beta=-b*p*lp/(q-1)/h/sqrt(1-l)
    I=np.eye(2*q+3)
    J=np.ones((q,q))/q
    W=sqrt(q/(q-1))*I[:,:q]@(np.eye(q)-J)
    Y=I[:,q:2*q]@(sqrt(1-g)*(np.eye(q)-J)+sqrt(1+(q-1)*g)*J)
    N=W[:,p:].sum(axis=1)
    N=N/np.linalg.norm(N)
    r=-sqrt(rho)*N+I[:,-3]/sqrt(p)
    part=beta*Y.sum(axis=1)/(1+(q-1)*g)
    x=part+sqrt(1-part@part)*I[:,-2]
    w=sqrt(l)*r+sqrt(1-l)*x
    F=sqrt(lp)*W-sqrt(1-lp)*Y
    D=I[:,:q]@I[:,:q].T+np.outer(I[:,-3],I[:,-3])
    E=F@F.T
    assert np.max(abs(F.T@F-np.eye(q)))<1e-12
    assert np.max(abs((D@E@D)@W-mu*W))<1e-12
    exp=np.array([l]*p+[-rho/(q-1)]*k)
    assert np.max(abs(w@W-exp))<1e-12
    f=(w@F)*sqrt(lp)
    assert np.max(abs(f-np.array([b*mu]*p+[0.]*k)))<1e-12
    assert np.linalg.norm((D@E-E@D)@x)<1e-12
    P=D-np.outer(r,r)+np.outer(w,w)
    assert np.linalg.norm(P@P-P)<1e-12
    def step(A,B):return np.linalg.matrix_power((2*A-I)@(2*B-I),2)
    U=step(P,D)
    T=step(D,E)
    assert np.linalg.norm(T-step(D,E+np.outer(I[:,-1],I[:,-1])))<1e-12
    V=T@U
    s,a,wf,ws,*_=trial(p,q,m)
    angles=sorted(np.angle(v) for v in np.linalg.eigvals(V) if v.imag>1e-10)
    expected=sorted([s,a]+[4*asin(sqrt(mu))]*(q-2))
    assert len(angles)==q and max(abs(x-y) for x,y in zip(angles,expected))<1e-11
    for n in (1,7,30,round(pi*p**1.5)):
        assert abs(w@np.linalg.matrix_power(V,n)@w-wf*cos(n*a)-ws*cos(n*s))<2e-10
    return s,a
def main():
    if not __debug__: raise RuntimeError('Assertions aktivieren')
    tests=0
    for p in (2,3,5,8,13,16,24,32):
        for q in sorted({p+1,p+2,2*p,3*p}):
            for m in (q+1,q+3,2*q):
                plane(p,q,m)
                tests+=1
    print(tests,'direkte Eigenwinkel- und Amplitudenprüfungen im Simplexmodell bestanden')
if __name__=='__main__':main()
