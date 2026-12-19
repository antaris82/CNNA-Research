"""First hits for the repeated motif, using the seven-vector Gram in minimal.py."""
from fractions import Fraction as F
from math import sqrt, log
from minimal import block

if not __debug__:
    raise RuntimeError("Enable assertions")


def first(q,m,l,exact):
    r,s,t=(F(i-1,i) for i in (q,m,l))
    d,h=s-r,t-s
    eta=r*d/s
    U=r*r*(t-r)/(q*q*t)
    V=s*s*h/t
    xi=r*s*h/(q*t)
    D=r*r*d/s
    # a, b, P_B a, P_C b, P_C a, e, f
    G=[[1,eta,D,xi,U,r,r/q],[eta,1,eta,V,xi,0,s],
       [D,eta,D,eta*V,eta*xi,0,eta*s],
       [xi,V,eta*V,V,xi,0,0],[U,xi,eta*xi,xi,U,0,0],
       [r,0,0,0,0,1,0],[r/q,s,eta*s,0,0,0,1]]
    delta=16*xi

    def dot(i,z):
        return sum(a*b for a,b in zip(G[i],z))

    def apply(i):
        z=[F(int(i==j)) for j in range(7)]
        for letter in block[::-1]:
            if letter=="A":
                z[0]-=2*dot(0,z)
            else:
                j,k=(1,2) if letter=="B" else (3,4)
                det=G[j][j]*G[k][k]-G[j][k]**2
                assert det>0
                x,y=dot(j,z),dot(k,z)
                z[j]-=2*(G[k][k]*x-G[j][k]*y)/det
                z[k]-=2*(G[j][j]*y-G[j][k]*x)/det
        return z

    cols=[apply(i) for i in range(7)]

    budget=F(2*q*q-1,q*q*(q+1)**2)
    if not exact:
        cols=[[float(t) for t in col] for col in cols]
        G=[[float(t) for t in row] for row in G]
        budget=float(budget)

    x,y=cols[5],cols[6]
    rows=list(zip(*cols))

    def advance(z):
        return [sum(a*b for a,b in zip(row,z)) for row in rows]

    for n in range(1,2*q*q+1):
        gap=2-dot(5,x)-dot(6,y)
        if gap>=budget:
            return n,float(n*delta)
        x,y=advance(x),advance(y)
    raise AssertionError("no crossing within control budget")


if __name__=="__main__":
    for kind,width in enumerate((lambda q:(q+1,q+2),lambda q:(2*q,4*q))):
        hits=[]
        for q in (4,8,12,16,24):
            k,t=first(q,*width(q),True)
            assert first(q,*width(q),False)[0]==k
            hits.append(k)
        assert hits==([4,10,18,30,61],[3,4,5,7,9])[kind]
        print(kind,"exact first hits at q = 4,8,12,16,24",hits)
        errors=[]
        for Q in (8,16,32,64):
            phase=sum(first(q,*width(q),False)[1] for q in range(Q,2*Q))
            errors.append(abs(phase-sqrt(2)*log(2)))
        assert errors[-1]<0.04 and errors[-1]<errors[0]
        print(kind,"absolute errors in sum of selected n times scale, floating point",
              [round(x,7) for x in errors])
