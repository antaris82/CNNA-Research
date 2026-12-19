"""Numerical check of the signed 64-letter word using the two exact frames."""
from decimal import Decimal as D, localcontext


def trial(q):
    p,m,l=[D(q+i) for i in range(3)]
    a,b=[(1-x**(-2)).sqrt() for x in (p,m)]
    r,s=1-1/p,1-1/m
    G=[[D(i==j) for j in range(8)] for i in range(8)]
    G[1][2]=G[2][1]=r
    G[5][6]=G[6][5]=s
    rows=[
        [0,0,-r/(a*m*m)],
        [-r*b/p,r/(p*m),r/m**2],
        [-b/p,1/(p*m),1/m**2],
        [-1/(p*m),-b/p,-b*s/p]]
    for i,row in enumerate(rows):
        for j,t in enumerate(row):
            G[i][4+j]=G[4+j][i]=t
    def inner(x,y):
        return sum(x[i]*y[j]*G[i][j] for i in range(8) for j in range(8))

    # Integer index +1, +2, +3, +4 represents -angle rotations on the four planes.
    def inverse(X):
        return [-i for i in reversed(X)]

    def comm(X,Y):
        return X+Y+inverse(X)+inverse(Y)

    P=comm([1],[2])
    R=comm([3],[4])
    W=comm(R,comm(P,comm([3],R)))
    assert len(W)==64
    def act(x):
        z=x[:]
        for j in reversed(W):
            k=2*(abs(j)-1)
            p0=[p,m,m,l][abs(j)-1]
            u=p0**(-2)
            cm=-8*u*(1-u)
            sn=4*(u*(1-u)).sqrt()*(1-2*u)*(1 if j>0 else -1)
            c=sum(t*v for t,v in zip(z,G[k]))
            d=sum(t*v for t,v in zip(z,G[k+1]))
            z[k]+=cm*c+sn*d
            z[k+1]+=cm*d-sn*c
        return z

    delta=4**7/(p*m**4*l**2)*r*s**2*b/p
    x=[D(j==0) for j in range(8)]
    y=act(x)
    assert abs(inner(y,y)-1)<D('1e-65')
    y[0]-=1
    y[4]+=delta
    return inner(y,y).sqrt()/delta


if __name__ == '__main__':
    with localcontext() as ctx:
        ctx.prec=80
        for q in (8,32,128,512,2048,8192,32768,131072):
            value=trial(q)
            print(q, 'relative residual',format(value,'.5E'))
            assert value<32/q
