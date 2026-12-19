"""Finite three-site comparisons on a radial Gram space, using exact fractions."""
from fractions import Fraction as F
from functools import lru_cache

N = 10
R = {0:0,1:2}
if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x, a, y):
    out = x.copy()
    for i, t in y.items():
        out[i] = out.get(i, 0) + a*t
        if not out[i]:
            del out[i]
    return out


# Internal branches expand below both addressed descendants.
# Other tails use the orthogonal basis R(k)-R(k+1), ending with R(N).
gram = {}

def dot(a,b):
    return sum((x*gram[i]*b[i] for i,x in a.items() if i in b), F())


def unit(site,i,k=0):
    return {(site,i,k): F(1)}


def profile(site,i,p):
    x = unit(site,i)
    if i == R.get(site):
        for j in range(p):
            x = add(x, F(1,p), profile(site+1,j,p))
        return x
    return add(x, 1, {(site,i,k): F(1) for k in range(p,N+1)})


def child(site,i,m):
    if i == R.get(site):
        return sector(site+1,m)
    return [unit(site,i,k) for k in range(2,m)]


def sector(site,p):
    cols = [b for i in range(p) for b in child(site,i,p)]
    h = profile(site,0,p)
    for i in range(1,p):
        w = profile(site,i,p)
        cols.append(add(h, -i, w))
        h = add(h, 1, w)
    return cols


def mirror(cols):
    for j,c in enumerate(cols):
        assert dot(c,c) > 0 and not any(dot(c,b) for b in cols[:j])
    data = [(c,F(-2)/dot(c,c)) for c in cols]
    def apply(x):
        y = x
        for c,r in data:
            t = dot(c,x)
            if t:
                y = add(y, t*r, c)
        return y
    return apply


@lru_cache(None)
def turn(site,p,m):
    D = mirror(sector(site,p))
    E = mirror([b for i in range(p) for b in child(site,i,m)])
    return lambda x: D(E(x))


def check(ell):
    global N
    N=ell
    gram.clear()
    for site in (0,1,2):
        for i in range(N):
            gram[site,i,0] = F(1)
            if i != R.get(site):
                for k in range(2,N+1):
                    gram[site,i,k]=F(1,k-1)-(F(1,k) if k<N else 0)
    turn.cache_clear()
    e,f,g=unit(0,0),unit(1,2),unit(2,3)
    A,B,C=turn(0,2,3),turn(1,3,9),turn(2,9,N)
    ops={'A':A,'B':B,'C':C}

    def run(x,word):
        for j in word:
            x=ops[j](x)
        return x

    def rows(x,k):
        return {key:v for key,v in x.items() if key[0]<k and key[2]==0}

    def ready(x,k=2):
        return ''.join(j for j,p,y in [('A',2,e),('B',3,f),('C',9,g)][:k]
                       if dot(x,y) and p*abs(dot(ops[j](x),y)) <= (p-1)*abs(dot(x,y)))

    mirrorD=mirror(sector(2,9))
    mirrorE=mirror([b for i in range(9) for b in child(2,i,N)])
    for col in gram:
        y=unit(*col)
        assert run(y,'CBAC')==run(y,'BA')
        if col[0]==2:
            assert run(y,'BA')==mirrorD(y)
            assert run(y,'CBA')==mirrorE(y)
    mu=F(N-9,9*(N-1))
    G=add(profile(1,2,3),-1,profile(1,2,9))
    a,b=(1-mu)/4,-(1-mu)/5
    r=add(add({},a,e),a+b,unit(0,1))
    for j in range(3):
        r=add(r,b,unit(1,j))
    assert A(r)==B(r)==C(r)==r
    x=add(r,1,G)
    assert ready(x)=='A'
    for word in ('CBA','BAC','AAAAABBBBBC'):
        y=run(x,word)
        assert dot(x,x)==dot(y,y)
        assert rows(x,3 if word=='CBA' else 2)==rows(y,3 if word=='CBA' else 2)
        assert ready(y)=='B' and run(y,word)==x
        assert dot(A(y),e)==a-(1-4*mu)/24 and dot(B(y),f)==b+(1-4*mu)/9
    assert run(x,'AAAAABBBBB'+'CBAC')==x
    x=run(e,'ABBBBAAB')
    assert rows(x,2)=={(0,0,0):F(29,32),(0,1,0):F(3,32),(1,0,0):F(5,96),
                       (1,1,0):F(5,96),(1,2,0):F(-19,96)}
    w=add(add(x,-F(11,32),G),F(19,96),add(profile(1,2,9),-1,f))
    assert not any(key[0]==2 for key in w)
    y=x
    cn,cp=F(1),2*mu-1
    for n in range(31):
        d,p=1-cn,1-(-1)**n
        assert rows(y,2)==rows(x,2) and dot(y,y)==1
        assert dot(A(y),e)==F(229,512)+F(11,384)*d-F(19,2304)*mu*p
        assert dot(B(y),f)==F(5,24)-F(11,144)*d-F(19,864)*mu*p
        assert dot(A(B(y)),e)==F(187,512)
        assert ready(y)==('A' if d<=F(9,44)+F(19,66)*mu*p else
                          'B' if d>=1-F(19,66)*mu*p else '')
        y=C(y)
        cn,cp=cp,2*(2*mu-1)*cp-cn
    if ell==10:
        y=run(e,'ABABBBAB')
        for h in ('C','B','A','BC'):
            assert ready(y,3)==h
            y=ops[h[0]](y)
    print("PASS",ell,len(gram),"echo columns, 3 paired returns and 31 phase samples")


if __name__=="__main__":
    for width in (10,11,15,19):
        check(width)
