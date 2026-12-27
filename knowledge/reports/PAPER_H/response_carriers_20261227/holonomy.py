from itertools import product,combinations
from sympy import eye,zeros,Matrix,trace
I=eye(9)
e=lambda a,i:I[:,3*a+i%3]
C=Matrix.hstack(*(e(a,i+1) for a in range(3) for i in range(3)))
Z=zeros(9)
F=(I+C+C*C)/3
Q=I-F
L=C-C.T
assert L*L==-3*Q and Q.rank()==6
def br(x,y):return x*y-y*x
def span(xs):
    if not xs:return []
    t=Matrix.hstack(*(x.vec() for x in xs))
    return [xs[i] for i in t.rref()[1]]
def comm(xs):return span([br(a,b) for a,b in combinations(xs,2)])
def closure(xs):
    w=span(xs);sizes=[len(w)]
    while True:
        t=span(w+comm(w))
        if len(t)==len(w):return w,tuple(sizes)
        w=t;sizes.append(len(t))
def D(a,b,s):
    R=I.copy();S=Z.copy()
    for i in range(3):
        d=e(a,i)-e(b,i+s);T=d*d.T/2
        R=(I-2*T)*R;S+=T
    assert S==(I-R)/2 and S*S==S and S.T==S and S*C==C*S
    return S
def permutation(A):
    return tuple(list(A[:,i]).index(1) for i in range(9))
def group(gs):
    gens=[permutation(x) for x in gs]
    g={tuple(range(9))}
    while True:
        t=g|{tuple(p[j] for j in q) for p in gens for q in g}
        if t==g:return len(g)
        g=t
def verify(A):
    assert all(x.T==-x and x*C==C*x and trace(L*x)==0 and Q*x*Q==x for x in A)
    if len(A)==8:
        assert len(comm(A))==8
        X=Matrix.hstack(*(x.vec() for x in A))
        adj=[Matrix.hstack(*(X.gauss_jordan_solve(br(x,y).vec())[0] for y in A)) for x in A]
        K=Matrix(8,8,lambda i,j:trace(adj[i]*adj[j]))
        assert all((-K)[:i,:i].det()>0 for i in range(1,9))
        r=X.T.rref()[1]
        print('rows column-major',r,'det',X[list(r),:].det(),'Killing det',K.det())
out={}
for i,j,k in product(range(3),repeat=3):
    Ds=[D(0,1,i),D(1,2,j),D(2,0,k)]
    a,b,c=[I-2*d for d in Ds]
    T=c*a*b*a
    h=(i+j+k)%3
    assert T*a*T*a==C**h
    assert all(C**h*x==x*C**h for x in Ds)
    W,H=closure(comm(Ds));B=comm(W)
    V,G=closure([Q*x*Q for x in comm(Ds)])
    assert len(B)==(0 if h==0 else 8)
    assert all(x.T==-x and x*C==C*x and trace(L*x)==0 and Q*x*Q==x for x in B)
    if (i,j)==(0,0):verify(B)
    key=(h,group((a,b,c)),H,G,len(B))
    out[key]=out.get(key,0)+1
print(out)
