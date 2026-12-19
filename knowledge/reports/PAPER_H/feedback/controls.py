from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions")

I = [[F(i == j) for j in range(4)] for i in range(4)]
G = (1, -1, -1, -1)


def add(*xs):
    return [sum(r) for r in zip(*xs)]


def scale(c, x):
    return [c * e for e in x]


def mul(A, B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]


def act(A, x):
    return [sum(v*w for v,w in zip(row,x)) for row in A]


def inv(A):
    return [[G[i]*G[j]*A[j][i] for j in range(4)] for i in range(4)]


def total(*matrices):
    return [add(*rows) for rows in zip(*matrices)]


def neg(A):
    return [scale(-1, row) for row in A]


def dot(x,y):
    return sum(a*b*c for a,b,c in zip(x,y,G))


def gen(w,v):
    return [[(w[i]*v[j]-v[i]*w[j])*G[j] for j in range(4)] for i in range(4)]


def trace(M):
    return sum(M[i][i] for i in range(4))


def boost(k):
    u = F(2)**k
    a, b = (u+1/u)/2, (u-1/u)/2
    B = [r[:] for r in I]
    B[0][:2], B[1][:2] = [a,b], [b,a]
    assert mul(B,inv(B)) == I
    return B


def check(xs, frames):
    us = [act(A,x) for A,x in zip(frames,xs)]
    links = [mul(frames[(j+1)%4],inv(frames[j])) for j in range(4)]
    fields = [[F(0)]*4 for _ in xs]
    jets, gaps = [], []
    for j,L in enumerate(links):
        k = (j+1)%4
        v, w = act(L,us[j]), us[k]
        c = dot(v,w)
        gaps.append(c)
        K = gen(w,v)
        assert inv(K) == neg(K)
        assert gen(us[j],act(inv(L),w)) == neg(mul(mul(inv(L),K),L))
        fields[k] = add(fields[k],v,scale(-c,w))
        fields[j] = add(fields[j],act(inv(L),w),scale(-c,us[j]))
        jets.append(mul(K,L))
    loop = I
    dloop = [[F(0)]*4 for _ in xs]
    descent = 0
    for j,L in enumerate(links):
        k = (j+1)%4
        assert dot(us[j],us[j]) == 1 and dot(us[j],fields[j]) == 0
        dloop = total(mul(jets[j],loop),mul(L,dloop))
        loop = mul(L,loop)
        descent += dot(us[k],add(act(jets[j],us[j]),act(L,fields[j])))
        descent += dot(fields[k],act(L,us[j]))
    assert loop == I
    assert descent == sum(dot(f,f) for f in fields) - sum(c*c-1 for c in gaps)
    return gaps, dloop, trace(mul(dloop,dloop))/2, descent


for m in map(F, [0, F(1,8), F(1,4), F(1,2), F(2,3)]):
    a,h = (1+2*m*m)/(1-2*m*m), 2*m/(1-2*m*m)
    points = [[a,i*h,j*h,F(0)] for i,j in [(1,1),(-1,1),(-1,-1),(1,-1)]]
    for square,xs in [(True,points),(False,points[:2]*2)]:
        gaps, d, coeff, slope = check(xs,[I]*4)
        assert gaps == [a*a]*4
        assert coeff == (-64*h**4 if square else 0)
        assert (slope < 0) == bool(h)
        frames = [boost(k) for k in (1,-2,3,0)]
        assert check(xs,frames) == (gaps,mul(mul(frames[0],d),inv(frames[0])),coeff,slope)
        print(f"a={a} h={h} square={square} trace2={coeff} dJ={slope}")
print("PASS: 10 initial configurations, each in two gauges. No numerical ODE integration.")
