import numpy as np
from math import sqrt
for depth in range(2,7):
 n=2**(depth+1)-1;m=n//2
 Id=np.eye(n)
 S=np.zeros((n,n));T=S.copy()
 for i in range(m):
    S[2*i+1:2*i+3,i]=1/sqrt(2)
    T[2*i+1:2*i+3,i]=[1/sqrt(2),-1/sqrt(2)]
 F=np.linalg.inv(Id-S/sqrt(2))/sqrt(2)
 L=3*T+S
 R=T@S.T-S@T.T
 J=np.block([[np.zeros_like(Id),sqrt(3)*L.T@F.T],[-sqrt(3)*F@L,-3*F@R@F.T]])
 D=-1j*J
 U=np.vstack([np.zeros((n,2)),F[:,1:3]])
 for z in [2-1j,-3-0.7j,3-6j,11.1-1.1j]:
    G=U.T@np.linalg.solve(z*np.eye(2*n)-D,U)
    r=0.
    h=sqrt(2)*z*z
    N=np.array([[3*z*z-3,-9+3j*z],[-9-3j*z,2*z*z-27]])
    for _ in range(depth-1):r=-h*h*np.linalg.inv(N+r*np.eye(2))[0,0]
    p=r+2*z*z
    expected=z/(p*p-30*p-9*z*z)*np.array([[p-6,-12+3j*z],[-12-3j*z,p-24]])
    assert np.max(abs(G-expected))<1e-10
 print(depth, 'finite transfer formula and dense parent resolvent agree')
