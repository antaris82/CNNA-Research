from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, sqrt, pi, factorial
import json
from pathlib import Path
import numpy as np
from scipy.linalg import expm
from scipy.integrate import quad
import sympy as sp

counts = {}
for b in range(1,8):
    for k in range(1,b+1):
        faces=list(combinations(range(b),k))
        assert len(faces)==comb(b,k)
        histories=list(permutations(range(b),k))
        assert {tuple(sorted(h)) for h in histories}==set(faces)
        assert len(histories)==len(faces)*factorial(k)
        for face in faces:
            L=[[F(int(i==j and i in face)) - F(int(i in face and j in face),k) for j in range(b)] for i in range(b)]
            pair=[[sum((F((int(i==u)-int(i==v))*(int(j==u)-int(j==v)),k) for u,v in combinations(face,2)),F(0)) for j in range(b)] for i in range(b)]
            assert L==pair
            assert sum(L[i][i] for i in range(b))==k-1
            counts['exact_face_response_checks']=counts.get('exact_face_response_checks',0)+1
        counts['insertion_histories']=counts.get('insertion_histories',0)+len(histories)

def mass(b):
    return F(1,8) if b==1 else F(b-1,b)**2
def sq_weight(j):
    return F(1,8) if j<2 else mass(j+1)-mass(j)
assert sq_weight(2)==F(7,36)
assert sq_weight(2)/(3*mass(2)*mass(3))==F(7,12)
for b in range(2,513):
    assert sum(sq_weight(j) for j in range(b))==mass(b)
    assert sum(sq_weight(j)/(3*mass(j)*mass(j+1)) for j in range(2,b))==(1/mass(2)-1/mass(b))/3
    counts['exact_weight_telescopes']=counts.get('exact_weight_telescopes',0)+2

maxerr=0.
finite_deriv=[]
def check(actual,expected,tol=2e-10):
    global maxerr
    err=float(np.max(np.abs(actual-expected)))
    assert err<tol,(err,tol)
    maxerr=max(maxerr,err)
    counts['matrix_checks']=counts.get('matrix_checks',0)+1
for B in [4,8,16,32,64]:
    # The final coordinate lumps the infinite tail; all earlier birth vectors are unchanged.
    w=np.sqrt([float(sq_weight(j)) for j in range(B)]+[float(1-mass(B))])
    Q=np.eye(B+1)-np.outer(w,w)
    Qprev=np.zeros_like(Q)
    vs=[]
    for b in range(1,B+1):
        D=np.diag([1.]*(b+1)+[0.]*(B-b))
        ww=D@w
        Qb=D-np.outer(ww,ww)/(ww@ww)
        v=(Qb-Qprev)[:,b]
        v/=np.linalg.norm(v)
        vs.append(v)
        check(Qb-Qprev,np.outer(v,v))
        Qprev=Qb
    V=np.stack(vs,1)
    check(V.T@V,np.eye(B));check(V@V.T,Q)
    minus=(np.eye(B+1)[0]-np.eye(B+1)[1])/sqrt(2)
    plus=Q@(np.eye(B+1)[0]+np.eye(B+1)[1])/sqrt(1.5)
    check(minus,-V[:,0]);check(plus@V[:,1],-sqrt(7/12))
    check(plus@V[:,1:]@V[:,1:].T,plus)
    J=sum((np.outer(V[:,j+1],V[:,j])-np.outer(V[:,j],V[:,j+1]) for j in range(0,B,2)),np.zeros_like(Q))
    check(J@J,-Q);check(J.T,-J);check(plus@J@minus,sqrt(7/12))
    Z=4*sqrt(3)/7*(np.outer(plus,minus)+np.outer(minus,plus))
    Bmat=np.eye(B+1)+(np.outer(minus,minus)-np.outer(plus,plus))/7
    for eta in [1/7,-1/7]:
        G=Bmat+1j*eta*J
        assert np.min(np.linalg.eigvalsh(G))>=6/7-abs(eta)-1e-12
        for eps in [-1,1]:
            x=sqrt(3/8)*plus+eps/sqrt(2)*minus
            exact=eta*sqrt(3)*sqrt(7/12)/7
            d=2*np.real(np.vdot(x,Z@(-1j*G@x)))
            check(d,exact)
            h=1e-5
            z=lambda t:np.real(np.vdot(expm(-1j*t*G)@x,Z@(expm(-1j*t*G)@x)))
            fd=(z(h)-z(-h))/(2*h)
            check(fd,exact,2e-9)
            moments=quad(lambda e:e*sqrt(4-e*e)/pi,0,2,epsabs=1e-12)[0]
            check(d*moments,4*sqrt(7)*eta/(21*pi))
            finite_deriv.append(float(d*moments))
# Exact two-projection plane, using s=sqrt(mu(1-mu)).
mu,r=sp.symbols('mu r',positive=True)
s=sp.sqrt(mu*(1-mu))
W=sp.Matrix([[2*mu-1,-2*s],[2*s,2*mu-1]])
x=sp.Matrix([-r,-r*mu/s])
direct=sp.simplify((W*W-sp.eye(2))*x)
assert all(sp.simplify(v)==0 for v in direct-sp.Matrix([4*r*mu,4*r*s]))
assert sp.simplify(direct.dot(direct)-16*r*r*mu)==0
inverse=sp.simplify((W.T*W.T-sp.eye(2))*x)
assert all(sp.simplify(v)==0 for v in inverse-sp.Matrix([4*r*mu*(3-4*mu),4*r*s*(4*mu-1)]))
assert sp.simplify(inverse.dot(inverse)-16*r*r*mu)==0
counts['symbolic_plane_checks']=4
for p in range(2,513):
    rho=F(p-1,p)
    fresh=-4*rho*rho/F(p+1)
    opposite=fresh*(4*F(1,p*p)-1)
    assert fresh<0 and (opposite==0 if p==2 else opposite>0)
    counts['exact_fresh_sign_checks']=counts.get('exact_fresh_sign_checks',0)+1
result=dict(status='PASS_FINITE_CONTROLS_ONLY',counts=counts,max_matrix_or_fd_error=maxerr,
            derivative_eta_positive=4*sqrt(7)/(147*pi),derivative_eta_negative=-4*sqrt(7)/(147*pi),
            note='finite tail lump used only for comparison; no native word/Lean execution')
print(json.dumps(result,indent=2))
Path(__file__).with_name('control-order-result.json').write_text(json.dumps(result,indent=2)+'\n')
