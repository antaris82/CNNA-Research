from itertools import combinations
from sympy import eye,zeros,ones,Matrix,Rational,trace
def br(x,y): return x*y-y*x
def span(xs):
    if not xs: return []
    piv=Matrix.hstack(*(x.vec() for x in xs)).rref()[1]
    return [xs[i] for i in piv]
def derived(xs): return span([br(a,b) for a,b in combinations(xs,2)])
def central(xs):
    if not xs:return 0
    return len(Matrix.hstack(*(Matrix.vstack(*(br(x,y).vec() for y in xs)) for x in xs)).nullspace())
def experiment(m,order=3):
    b=m*order
    I=eye(b)
    C=Matrix.hstack(*(I[:,order*(k//order)+(k+1)%order] for k in range(b)))
    def P(i,j):
        d=I[:,i]-I[:,j]
        return d*d.T/2
    raw=[br(P(i,j),P(i,k)) for i,j,k in combinations(range(b),3)]
    def avg(a):return sum((C**k*a*(C.T)**k for k in range(order)),zeros(b))/order
    direct=span([x for x in raw if x*C==C*x])
    K=span([avg(x) for x in raw])
    assert all(x*C==C*x and x.T==-x and x*ones(b,1)==zeros(b,1) for x in K)
    D=derived(K)
    print('m cycle b raw_rank individually_fixed avg_rank centre derived',m,order,b,len(span(raw)),len(direct),len(K),central(K),len(D),flush=True)
    if order!=3:return
    Q=I-sum((C**k for k in range(3)),zeros(b))/3
    L=C-C.T
    assert L*L==-3*Q
    B=span([Q*x*Q for x in K])
    A=derived(B)
    assert all(x==Q*x*Q and x*L==L*x and trace(L*x)==0 for x in A)
    assert len(B)==m*m and len(A)==m*m-1 and len(derived(A))==len(A)
    if m==3:
        assert len(span(D+A))==len(A)==len(D)==8
        X=Matrix.hstack(*(x.vec() for x in A))
        adj=[Matrix.hstack(*(X.gauss_jordan_solve(br(x,y).vec())[0] for y in A)) for x in A]
        Kform=Matrix(8,8,lambda i,j:trace(adj[i]*adj[j]))
        assert all((-Kform)[:i,:i].det()>0 for i in range(1,9))
        print('negative definite Killing form; det', Kform.det())
        U=Matrix.hstack(*(I[:,3*i]+I[:,3*i+1]+I[:,3*i+2] for i in range(3)))
        assert all(x*U==zeros(9,3) for x in A)
        print('individual C-fixed brackets derived',len(derived(direct)))
        assert all(x*x.T==3*Q for x in [L])
        print('first generic mixing of block means',next(i for i,x in enumerate(raw) if Q*x*(I-Q)!=zeros(9)))
    print('contrast rank, restricted avg rank, derived',Q.rank(),len(B),len(A),flush=True)
for m in (1,2,3,4):experiment(m)
experiment(1,9)
