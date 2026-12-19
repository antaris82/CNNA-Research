"""Exact Taylor search and rational checks for MINIMAL.md."""
from fractions import Fraction as F


if not __debug__:
    raise RuntimeError("Enable assertions")

motif="ABCBCAC"
block=motif*2
identity=tuple(tuple(int(i==j) for j in range(25)) for i in range(5))


def mix(row,*terms):
    out=[-a for a in row]
    for deg,factor,source in terms:
        shift=5*deg
        for i in range(25-shift):
            out[i+shift] += factor*source[i]
    return tuple(out)


def dyadic(letter,rows):
    a,b,u,v,t=rows
    if letter=="A":
        a=mix(a,(1,-4,u),(3,24,u),(2,-4,b),(4,8,b),(3,-8,v),(3,-96,t))
    elif letter=="B":
        b=mix(b,(1,-2,v),(3,6,v),(1,-8,t),(3,40,t))
        u=mix(u,(1,-2,a))
    else:
        v=mix(v,(1,-2,b),(2,-4,u),(4,8,u))
        t=mix(t,(3,-2,a))
    return a,b,u,v,t


def consec(letter,rows):
    a,b,u,v,t=rows
    if letter=="A":
        a=mix(a,(1,-2,u),(2,4,u),(3,-2,u),(2,-2,b),(3,2,b),(2,-2,v),(3,8,v),(4,-18,v),(2,-4,t),(3,12,t),(4,-16,t))
    elif letter=="B":
        b=mix(b,(1,-2,v),(2,8,v),(3,-20,v),(4,40,v),(1,-2,t),(2,8,t),(3,-18,t),(4,32,t))
        u=mix(u,(1,-2,a))
    else:
        v=mix(v,(1,-2,b),(2,-2,u),(3,2,u))
        t=mix(t,(2,-2,a))
    return a,b,u,v,t


def classify(rows):
    for degree in range(5):
        d=[rows[i][5*degree+j]-identity[i][5*degree+j]
           for i in range(5) for j in range(5)]
        if any(d):
            if degree and d[1]==-d[5] and all(not x for j,x in enumerate(d) if j not in (1,5)):
                return "turn",degree,d[5]
            return "other",degree,0
    return "unknown",5,0


def search(letter_formula,degree_wanted,coefficient):
    frontier=[("",identity)]
    hits={}
    count=0
    for length in range(1,15):
        frontier=[(letter+s,letter_formula(letter,rows)) for s,rows in frontier
                  for letter in 'ABC' if not s.startswith(letter)]
        assert len(frontier)==3*(2**(length-1))
        count+=len(frontier)
        for word,rows in frontier:
            kind,degree,coeff=classify(rows)
            assert kind!="unknown"
            if kind=="turn":
                hits[word]=(degree,coeff)
    rotations={s[j:]+s[:j] for s in (block,block[::-1]) for j in range(14)}
    assert len(rotations)==14 and set(hits)==rotations
    assert {d for d in hits.values()}=={(degree_wanted,coefficient),(degree_wanted,-coefficient)}
    assert hits[block]==(degree_wanted,coefficient)
    assert count==49149
    print(letter_formula.__name__,count,"reduced words through length 14, no undetermined jets, 14 shortest rotations")


def check(q,m,l):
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
    for i,x in enumerate(cols):
        for j,y in enumerate(cols):
            assert sum(a*dot(k,y) for k,a in enumerate(x))==G[i][j]
    H=2*sum(1-cols[i][i] for i in range(5))
    J=dot(6,cols[5])-dot(5,cols[6])
    err=H/delta**2+2-2*J/delta
    ratio2=eta**2*d/h
    if m==q*q and l==m+1 and q>2:
        assert err>ratio2/10
        assert err<1000*ratio2
        if q>=256:
            assert ratio2>q/2
        return
    assert 0<err<F(1000,q)
    if q>=64:
        assert J>0


if __name__=="__main__":
    search(dyadic,4,64)
    search(consec,3,16)
    for q in (2,4,16,64,256,1024,4096,65536):
        for m,l in ((2*q,4*q),(q+1,q+2)):
            check(q,m,l)
    for q in (4,16,64,256,1024,4096):
        check(q,q*q,q*q+1)
    print("16 rational Gram, isometry and scaled error checks, 6 wide-gap tests")
