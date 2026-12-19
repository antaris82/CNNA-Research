"""Exact raw-edge check for an ordered parent and child, standard library only."""
from fractions import Fraction as F


def check(ok, *msg):
    if not ok:
        raise ArithmeticError(*msg)


def dot(a, b):
    return sum((x*y for x,y in zip(a,b, strict=True) if x and y), F())


def sub(a,b):
    return tuple(x-y for x,y in zip(a,b,strict=True))


def scale(a,t):
    return tuple(x*t for x in a)


def matrix(A,v):
    return tuple(dot(row,v) for row in A)


def unit(n,i):
    return tuple(F(i==j) for j in range(n))


def project(G, basis):
    # Orthogonalize the actual drop profiles in the geometric series Gram.
    cols=[]
    for b in basis:
        for a,da in cols:
            b=sub(b,scale(a,dot(da,b)))
        gb=matrix(G,b)
        length=dot(b,gb)
        check(length>0,"dependent basis")
        cols.append((b,scale(gb,1/length)))
    def proj(v):
        vout=[F()]*len(v)
        for a,da in cols:
            coef=dot(da,v)
            for i,z in enumerate(a):
                if z:
                    vout[i]+=z*coef
        return tuple(vout)
    return proj


def parent(p):
    # per branch coordinate pair: root unit and a uniform radial tail
    G=tuple(scale(unit(2*p,i), F(1,p-1) if i%2 else F(1)) for i in range(2*p))
    h=lambda i:tuple(F(j//2==i) for j in range(2*p))
    P=project(G,[sub(h(i),h(p-1)) for i in range(p-1)])
    seed=unit(2*p,0)
    y=sub(seed,scale(P(seed),2))
    check(dot(y,matrix(G,y))==1 and y[1]==-2*F(p-1,p)**2,"parent")
    return y


def energy(x,G):
    return dot(x,matrix(G,x))


def experiment(p,q,m,steps=6,show=False):
    check(2<=p<q<m)
    y=parent(p)
    # per i: f_i, R_i(p), R_i(q), R_i(m)
    K=(None,p,q,m)
    def gram(i,j):
        if i//4!=j//4:
            return F()
        if not (i%4 and j%4):
            return F(i==j)
        return F(1,max(K[i%4],K[j%4])-1)
    G=tuple(tuple(gram(i,j) for j in range(4*q)) for i in range(4*q))
    def profile(i,r):
        return unit(4*q,4*i+r)
    h=lambda i:tuple(F(j//4==i and j%4 in (0,2)) for j in range(4*q))
    D=project(G,[sub(profile(i,1),profile(i,2)) for i in range(q)]
        +[sub(h(i),h(q-1)) for i in range(q-1)])
    E=project(G,[sub(profile(i,k),profile(i,3)) for i in range(q) for k in (1,2)])
    def turn(z):
        u=sub(scale(E(z),2),z)
        return sub(scale(D(u),2),u)
    def edge(z,i,j):
        return sum((z[4*i+k]/K[k] for k in (1,2,3) if j<K[k]), F())
    init=tuple(y[1]/p if i//4<p and i%4 in (0,1) else F() for i in range(4*q))
    z=init
    H=tuple(F(i%4 in (0,2)) for i in range(4*q))
    K0=tuple(F(i%4==2)-F(i%4==3) for i in range(4*q))
    zero=scale(H,F())
    check(E(H)==K0 and E(K0)==K0 and D(H)==D(K0)==zero,"uniform tail split")
    h0=tuple(F(i%4 in (0,2) and i//4<p) for i in range(4*q))
    B0=sub(init,scale(h0,y[1]/p))
    check(D(B0)==E(B0)==B0,"common fixed space")
    c=-2*F(p-1,p)**2
    mu=F(m-q,q*(m-1))
    u,v=F(1),2*mu-1
    d=F(1)
    for n in range(steps+1):
        row=z[::4]
        expect=tuple(c*(F(1,q)+d*(F(i<p,p)-F(1,q))) for i in range(q))
        check(row==expect,"raw row",p,q,m,n,row,expect)
        check(energy(z,G)==energy(init,G)==c*c/(p-1),"norm")
        check(dot(row,row)==c*c*(F(1,q)+d*d*(F(1,p)-F(1,q))),"row energy")
        if n==1:
            check((len(set(row))==1)==((p,q,m)==(2,3,9)),"one-turn equalization")
        if show:
            print(n,','.join(map(str,row)),dot(row,row),edge(z,2,0),energy(sub(z,init),G))
        if (p,q,m)==(2,3,9):
            if n==3:
                check(sub(z,init)==scale(K0,F(1,3)),"exact vector difference")
                check(energy(sub(z,init),G)==F(1,8) and edge(z,2,0)==F(2,27),"hidden clock")
            if n==6:
                check(z==init,"return")
        z=turn(z)
        d+=2*v
        u,v=v,2*(2*mu-1)*v-u


if __name__=="__main__":
    print("n edge_row row_energy next_edge(2,0) squared_distance_from_start")
    experiment(2,3,9,show=True)
    total=0
    for p in range(2,8):
        for q in range(p+1,9):
            for m in sorted(set([q+1,q+3,3*q])):
                experiment(p,q,m)
                total+=1
    print(total,"arity triples at 7 times each verified:",total*7,"rows")
