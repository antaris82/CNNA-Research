import sympy as s
import numpy as np
from math import sqrt
q=s.sqrt(3); r=s.sqrt(2); z=s.symbols('z'); rho=s.symbols('r'); y=s.symbols('y')
identity=s.eye(3)
w=s.Matrix([q/2,s.Rational(1,2),0]);u=s.Matrix([0,1,1])/4;v=s.Matrix([0,-1,1])/4
def factor(w,z):return identity-w*w.T-8*z*z.T+4*w*z.T-2*z*w.T
C=s.diag(q,1,1);W=factor(-w,v)*factor(w,u)
J=(W-W.T)*s.Rational(16,5)
assert C.inv()*W*C*16==s.Matrix([[1,9,-2],[-18,-2,-12],[-21,3,10]])
assert C.inv()*J*C==s.Matrix([[0,3,1],[-9,0,-3],[-3,3,0]])
assert J**3==-39*J and (W-identity)*C*s.Matrix([-1,-1,3])==s.zeros(3,1)
a=s.Matrix([q,-3,0]);b=s.Matrix([0,3,1]);assert J==a*b.T-b*a.T
h=s.Matrix([[3*z*z-3,-9+3*s.I*z],[-9-3*s.I*z,2*z*z-27]])
p=s.expand(rho*(h+rho*s.eye(2)).det()+2*z**4*(h[1,1]+rho)).subs(z**2,y)
target=rho**3+(5*y-30)*rho**2+(8*y*y-96*y)*rho+4*y**3-54*y**2
assert s.expand(p-target)==0
assert s.discriminant(target,rho).expand()==(36*y**2*(2*y**3-263*y**2-1656*y+68400)).expand()
beta=(8-s.sqrt(19))/15
assert s.simplify(1-s.Rational(15,16)*beta-s.Rational(9,32)-(7+2*s.sqrt(19))/32)==0
assert s.simplify((s.Rational(3,32)*beta**2+s.Rational(1,8)*(1-3*beta/2)**2)/(1-5*beta**2)-(2+s.sqrt(19))/80)==0
print('9 exact symbolic identities passed')
def check(depth):
    n=2**(depth+1)-1;m=n//2
    Id=np.eye(n)
    S=np.zeros((n,n));T=S.copy()
    for i in range(m):
        S[2*i+1:2*i+3,i]=1/sqrt(2)
        T[2*i+1:2*i+3,i]=[1/sqrt(2),-1/sqrt(2)]
    F=np.linalg.inv(Id-S/sqrt(2))/sqrt(2)
    Q=(Id-S/sqrt(2))@(Id-S.T/sqrt(2))*2
    L=3*T+S;R=T@S.T-S@T.T
    J=np.block([[np.zeros_like(Id),sqrt(3)*L.T@F.T],[-sqrt(3)*F@L,-3*F@R@F.T]])
    I=np.eye(2*n);A=-1j*J
    X=np.block([[Id,np.zeros_like(Id)],[np.zeros_like(Id),F@Q]])
    for z in [2+1j,-3+0.7j,3+6j,11.1+1.1j]:
        P=z*z*Q-3*L@L.T-3j*z*R
        inv=np.linalg.inv(X.T@(z*I-A)@X)
        assert np.max(abs(inv[n:,n:]-z*np.linalg.inv(P)))<1e-10
        b=2*z*z;h=sqrt(2)*z*z
        N=np.array([[3*z*z-3,-9+3j*z],[-9-3j*z,2*z*z-27]])
        r=0.
        for _ in range(depth):r=-h*h*np.linalg.inv(N+r*np.eye(2))[0,0]
        assert abs(1/(b+r)-np.linalg.inv(P)[0,0])<1e-10
    print(depth, 'finite Schur and root recursion matched direct inversions')
for d in range(1,7):check(d)
def compare_static(depth):
    n=2**(depth+1)-1;m=n//2
    Id=np.eye(n)
    S=np.zeros((n,m));T=S.copy()
    for i in range(m):
        S[2*i+1:2*i+3,i]=1/sqrt(2)
        T[2*i+1:2*i+3,i]=[1/sqrt(2),-1/sqrt(2)]
    C=(3*S-T)/sqrt(2)
    Z=np.vstack([-sqrt(3/2)*Id[:,:m],sqrt(2)*(C-1.5*Id[:,:m])])/4
    Z[n,:]=0
    gram=Z.T@Z
    assert np.max(abs(gram-(np.eye(m)-3/16*(C[:m,:]+C[:m,:].T)-9/32*np.outer(Id[0,:m],Id[0,:m]))))<1e-12
    proj=Z@np.linalg.solve(gram,Id[0,:m]/4)
    rm=(proj[0]**2)*(2/3)
    cones=[(proj[0]**2)/6]*2
    for v in range(1,n):
        s=v
        while s>=3:s=(s-1)//2
        cones[s-1]+=proj[v]**2+proj[n+v]**2
    target=2/(7+2*sqrt(19))
    k=4*target
    errors=abs(np.array([proj@proj,rm,*cones])-np.array([target,k*k/16,k*k*(1/64+(2+sqrt(19))/80),k*k*(1/64+4*(2+sqrt(19))/80)]))
    print('finite Z projection max error at depth',depth,max(errors))
    return max(errors)
errors=[compare_static(d) for d in range(1,10)]
assert all(b<a for a,b in zip(errors,errors[1:]))
