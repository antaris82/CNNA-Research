"""Finite Gram audit of the projected permutation law. All arithmetic is rational."""
from sympy import eye,zeros,ones,Matrix,Rational,diag
def swap(a,b,g):
    s=list(range(9))
    for u,v in enumerate(g):
        i,j=3*a+u,3*b+v
        s[i],s[j]=j,i
    return tuple(s)
def group(gs):
    U={tuple(range(9))}
    while True:
        V=U|{tuple(p[j] for j in q) for p in gs for q in U}
        if U==V:return U
        U=V
def test(q,perms,central=False):
    a=Rational(q-1,q)
    I=eye(q);O=zeros(q);H=I-ones(q)/q
    V=I.col_join(O); S=O.col_join(H)
    G=(I.row_join(-H)).col_join((-H).row_join(H/a))
    P=(O.row_join(O)).col_join((-a*H).row_join(H))
    assert G.rank()==2*q-2+1 and P**2==P and P.T*G==G*P
    assert P*V==-a*S and P*S==S
    E=eye(2*q)
    def lift(B):
        return E+V*(B-I)*V.T*G
    for p in perms:
        B=I[:,list(p)];U=lift(B)
        assert U.T*G*U==G and U*V==V*B
        assert P*U*S==S*((1-a)*I+a*B)
        R=(E-P)*U*S
        assert R.T*G*R==a*(1-a)*(S*(B-I)).T*G*(S*(B-I))
    d=I[:,0]-I[:,1];v=V*d;w=P*v
    R=E-v*v.T*G
    B=I-d*d.T
    assert R==lift(B)
    assert w.T*G*w==Matrix([[2*a]])
    assert P*R*w==(1-2*a)*w
    assert (E-w*w.T*G/a)*S==S*B
    assert P*R*R*w==w and (P*R*P)**2*w==(1-2*a)**2*w
    if central:
        C=I[:,[3*i+(r+1)%3 for i in range(3) for r in range(3)]]
        assert tuple([3*i+(r+1)%3 for i in range(3) for r in range(3)]) in perms
        Q=I-(I+C+C*C)/3
        U=lift(C)
        X=S*Q
        assert U**3==E and Q.rank()==6
        read=[P*U**n*X for n in range(4)]
        split=[(P*U*P)**n*X for n in range(4)]
        for n in range(4):
            assert read[n].T*G*read[n]==([1,Rational(19,27),Rational(19,27),1][n])*X.T*G*X
            assert split[n].T*G*split[n]==Rational(19,27)**n*X.T*G*X
        assert P*U*(E-P)*U*X==read[2]-split[2]
        print('exact full reads: 1 19/27 19/27 1; three resets:',Rational(19,27)**3)
    print(q,len(perms),'reflection projected eigenvalue',1-2*a,'complement share',4*a*(1-a))
for q in range(2,13):
    p=[1,0]+list(range(2,q))
    if q!=9:test(q,{tuple(p)})
    else:
        gs=[swap(0,1,[0,1,2]),swap(1,2,[0,1,2]),swap(2,0,[1,2,0])]
        perms=group(gs)
        assert len(perms)==54
        test(q,perms,True)
