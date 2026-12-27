import sympy as sp

r = sp.sqrt(2)
e0, e1, e2 = [sp.eye(3)[:, i] for i in range(3)]
for lam in [1, -1, (-1+sp.I*sp.sqrt(3))/2, (-1-sp.I*sp.sqrt(3))/2]:
    A, B, F = (e0-e1)/r, (e1-e2)/r, (e2-lam*e0)/r
    h = lambda u, v: sp.simplify((u.conjugate().T*v)[0])
    assert all(h(u,u)==1 for u in (A,B,F))
    z = sp.simplify(h(A,B)*h(B,F)*h(F,A))
    assert sp.simplify(z+sp.conjugate(lam)/8)==0
    assert sp.simplify(z*sp.conjugate(z))==sp.Rational(1,64)
    print('lambda',lam,'Bargmann',sp.expand(z),'norm squared',sp.simplify(z*sp.conjugate(z)))

q=9
a=sp.Rational(q-1,q)
H=sp.eye(q)-sp.ones(q,q)/q
G=H/a
M=sp.zeros(q)
for k in range(q): M[3*(k//3)+(k+1)%3,k]=1
T=(1-a)*sp.eye(q)+a*M
assert G-T.T*G*T==a*(1-a)*(M-sp.eye(q)).T*G*(M-sp.eye(q))
u=sp.Matrix([1,-1,0,0,0,0,0,0,0])
en=lambda v:(v.T*G*v)[0]
full=[sp.simplify(en(((1-a)*sp.eye(q)+a*M**k)*u)/en(u)) for k in range(4)]
reset=[sp.simplify(en(T**k*u)/en(u)) for k in range(4)]
assert full==[1,sp.Rational(19,27),sp.Rational(19,27),1]
assert reset==[1,sp.Rational(19,27),sp.Rational(361,729),sp.Rational(6859,19683)]
print('full',full,'reset',reset)
