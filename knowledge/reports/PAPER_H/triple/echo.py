"""Rational controls for ECHO.md. No third-party dependencies."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(x, t, y):
    z=x.copy()
    for i, v in y.items():
        z[i]=z.get(i,0)+t*v
        if not z[i]:
            del z[i]
    return z


def comm(x,y):
    return x+y+x[::-1]+y[::-1]


def reduce(word):
    out=''
    for i in word:
        out=out[:-1] if out and out[-1]==i else out+i
    return out


X=comm("A","B")
Y=comm("B","C")
L=reduce(comm(Y,comm(X,Y)))
assert L=="BCBCABACBCBABACBCBABABCBCABA"
labels=comm("2323",comm("0101","2323"))


def block(q,m,l):
    r,s,t=(F(i-1,i) for i in (q,m,l))
    d,h=s-r,t-s
    u,v=r*r*d/s,s*s*h/t
    z=r*d/s
    w=r*v/(q*s)
    G=[[1,u,z,w,r,r/q],[u,u,z,z*v,0,z*s],[z,z,1,v,0,s],
       [w,z*v,v,v,0,0],[r,0,0,0,1,0],[r/q,z*s,s,0,0,1]]
    delta=64*z*v

    def dot(x,y):
        return sum((G[i][j]*a*b for i,a in x.items() for j,b in y.items()), F())

    def act(y):
        for letter in labels[::-1]:
            i=int(letter)
            y=add(y,-2*dot({i:1},y)/G[i][i],{i:1})
        return y

    cols=[act({i:1}) for i in range(6)]
    for i in range(6):
        for j in range(6):
            assert dot(cols[i],cols[j])==G[i][j]
    H=2*sum(1-cols[i].get(i,0) for i in range(4))
    J=dot(cols[4],{5:1})-dot(cols[5],{4:1})
    err2=H/delta**2+2-2*J/delta
    assert 0<err2<F(400,q)
    return G,cols,delta,err2


def direct(q,m,l,G,cols):
    N=l
    sites=[(),(0,),(0,0)]
    weights={0:F(1),N:F(1,N-1)}
    weights.update({k:F(1,k*(k-1)) for k in range(2,N)})

    def dot(x,y):
        return sum((weights[i[1]]*v*y[i] for i,v in x.items() if i in y),F())

    @lru_cache(None)
    def profile(c,p):
        y={(c,0):F(1)}
        if c in sites:
            for i in range(p):
                y=add(y,F(1,p),profile(c+(i,),p))
        else:
            y.update({(c,k):F(1) for k in range(p,N+1)})
        return y

    def project(x,site,p):
        vec=[profile(site+(i,),p) for i in range(p)]
        row=[dot(x,c)/dot(c,c) for c in vec]
        avg=sum(row)/p
        z={}
        for i in range(p):
            z=add(z,row[i]-avg,vec[i])
        return z

    def proj(i,x):
        return project(x,sites[i],(q,m,l)[i])

    e,f=({(c,0):F(1)} for c in sites[1:])
    a=add({},F(q,q-1),proj(0,e))
    b=add({},F(m,m-1),proj(1,f))
    basis=[a,proj(1,a),b,proj(2,b),e,f]
    for i,x in enumerate(basis):
        assert [dot(x,y) for y in basis]==G[i],(i,[dot(x,y) for y in basis],G[i])
        z=x
        for letter in L[::-1]:
            z=add(z,-2,proj("ABC".index(letter),z))
        for j,c in cols[i].items():
            z=add(z,-c,basis[j])
        assert z=={},(i,[dot(y,z) for y in basis],dot(z,z))


if __name__=="__main__":
    small=list(combinations(range(2,9),3))
    for p in small:
        G,cols,delta,err=block(*p)
        direct(*p,G,cols)
    tests=0
    for q in (16,64,256,1024,4096,65536):
        for m,l in [(q+1,q+2),(2*q,4*q),(q+1,q*q),(q*q,q*q+1),(2*q,q**4)]:
            G,cols,delta,err=block(q,m,l)
            if q>=256:
                assert 0<cols[4][2]
            tests+=1
    print(len(small),"triples, 210 full-word columns, 1260 direct Gram entries")
    print(tests,"additional scaled generator checks, word",L)
