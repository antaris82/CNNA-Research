"""Direct exact insertion checks for MEMORY_ECHO.md."""
from fractions import Fraction as F
from itertools import combinations
from echo import block, add, comm

if not __debug__:
    raise RuntimeError("Enable assertions")


def test(q,m,l):
    G,cols,delta,_=block(q,m,l)
    r,s,t=(F(i-1,i) for i in (q,m,l))
    d,h=s-r,t-s
    Y="2323"
    Z=comm("0101",Y)
    e={4:F(1)}

    def changes(word,x,extra=()):
        y=x
        for letter in word[::-1]:
            i=int(letter)
            g=sum((G[i][j]*c for j,c in y.items()), F())
            if extra:
                g+=extra[i]
            y=add(y,-2*g/G[i][i],{i:1})
        return add(y,-1,x)

    def f(x):
        return sum(G[5][i]*c for i,c in x.items())

    z=add(e,1,changes(Y[::-1]+Z[::-1],e))
    assert f(add(changes(Y,changes(Z,z)),-1,changes(Z,changes(Y,z))))==f(cols[4])
    result=F()
    allocated=F()
    for lo,hi in [(0,q),(q,m),(m,l)]:
        row=[r/q**2 if lo<q else 0,r*d/m if lo<m else 0,
             s/m if lo<m else 0,s*h if lo<m else -s/l]
        def insert(left,right):
            y=changes(right,z)
            coeff=sum(row[i]*c for i,c in y.items())*(hi-lo)
            return f(changes(left,{},[c*coeff for c in row]))
        val=(insert(Y,Z)-insert(Z,Y))/delta
        expected=t*h*(hi-lo) if lo<m else t*m/l
        assert expected==row[3]**2*(hi-lo)/G[3][3]
        assert (val-expected)**2<F(100,q)
        allocated+=expected
        result+=val
    assert allocated==t
    assert (result-f(cols[4])/delta)**2<F(100,q)
    return result


if __name__=="__main__":
    triples=list(combinations(range(2,9),3))
    for q in (16,64,256,1024,4096,65536):
        triples.extend([(q,q+1,q+2),(2*q,3*q,6*q),(q,q*q,q*q+1),(q,q+1,q*q)])
    for p in triples:
        test(*p)
    print(len(triples),"exact block expansions,",3*len(triples),"third-row band insertions")
