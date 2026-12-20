import numpy as np
from scipy.integrate import quad_vec
from math import sqrt,pi
yn,lo,hi=sorted(np.roots([2,-263,-1656,68400]))
lo=sqrt(lo);hi=sqrt(hi)
def f(x):
    y=x*x
    p=min(np.roots([1,-y-30,24*y,18*y*y]),key=lambda v:v.imag)
    rho=(x/p).imag/pi
    A=(p/(p*p-30*p-9*y))*np.array([[p-6,-12+3j*x],[-12-3j*x,p-24]])
    return np.array([rho, *(rho*np.outer(A[0].conj(),A[0])).ravel(),*(rho*np.outer(A[1].conj(),A[1])).ravel()])
a,err=quad_vec(f,lo,hi,epsabs=1e-12,epsrel=1e-12)
g=2*a.real
print('error estimate',2*err,'moving mass f_a',g[0])
M=g[1:].reshape(2,2,2)
print('extra channel gram',M)
d=7+2*sqrt(19)
print('sum rule error',np.max(abs(M.sum(axis=0)+2/d*np.array([[1,2],[2,4]])-np.eye(2))))
print('stationary shift',d)
for i in [0,1]:
 print('min over inputs',i,np.linalg.eigvalsh(M[i]))
for b in [[1,1],[1,-1],[2,-1],[1,0],[0,1]]:
    b=np.array(b)/np.linalg.norm(b)
    k=8*(b[0]+2*b[1])/d
    total=np.array([k*k/16,*[b@M[i]@b+k*k*(1/64+(1+i)**2*(2+sqrt(19))/80) for i in [0,1]]])
    print('input',b,'row and two cones',total, 'sum',total.sum())
