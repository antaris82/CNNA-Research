"""Exact two-edge trigger experiments on the resonant adjacent pair."""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Enable assertions for these controls")

e, L, Z, J, S, T, h, k, f = range(9)
weights = [1,F(3,2),F(1,2),F(1,4),F(1,2),F(1,8),F(1,4),F(1,16),1]
cross = [(S,T,F(1,8)),(h,k,F(1,16)),(f,h,F(-1,3)),(f,S,F(1,3))]

def inner(x,y):
    return sum(a*b*c for a,b,c in zip(x,y,weights))+sum(
        v*(x[i]*y[j]+x[j]*y[i]) for i,j,v in cross)

def unit(i):
    return tuple(F(i==j) for j in range(len(weights)))

def add(x,a,y):
    return tuple(i+a*j for i,j in zip(x,y))

def reflect(x,*dirs):
    for d in dirs:
        x = add(x,-2*inner(x,d)/inner(d,d),d)
    return x

V = tuple(map(F,(1,-1,-1,1,1,0,1,0,0)))

def A(x):
    return reflect(reflect(x,unit(J),unit(h),unit(Z)),V)

def B(x):
    y = reflect(x,unit(T),unit(k))
    return reflect(y,unit(h))

def read(x):
    return (x[e], inner(unit(f),x), (x[S]/3+x[h]/6))

def apply(x,word):
    for letter in word:
        x = {'a':A,'b':B}[letter](x)
    return x

def guard(x):
    a,b,_=read(x)
    return (0 < abs(a) and abs(read(A(x))[0]) <= abs(a)/2,
            0 < abs(b) and abs(read(B(x))[1]) <= 2*abs(b)/3)


def radial_check():
    # Coordinates (branch, width). Width zero is an edge, positive width
    # a whole infinite tail. -1 labels the upper sibling and -2 the entering edge.
    def coord(i,p=0):
        return {(i,p):F(1)}

    def lin(*terms):
        out={}
        for c,x in terms:
            for i,v in x.items():
                out[i]=out.get(i,0)+c*v
        return {i:v for i,v in out.items() if v}

    def dot(x,y):
        return sum(a*b*(F(1,max(p,q)-1) if p and q else F(p==q))
                   for (i,p),a in x.items() for (j,q),b in y.items() if i==j)

    def reflection(x,cols):
        for i,col in enumerate(cols):
            assert dot(col,col)>0 and all(dot(col,v)==0 for v in cols[:i])
        return lin((1,x),*((-2*dot(x,v)/dot(v,v),v) for v in cols))

    def arm(i,p):
        return lin((1,coord(i)),(1,coord(i,p)))

    def diff(i,p,q):
        return lin((1,coord(i,p)),(-1,coord(i,q)))

    def contrast(p,j):
        return lin(*[(1,arm(i,p)) for i in range(j)],(-j,arm(j,p)))

    def mean(cols):
        return lin(*[(F(1,len(cols)),c) for c in cols])

    js=[diff(i,2,3) for i in range(2)]
    ks=[diff(i,3,9) for i in range(3)]
    lower_base=js+[contrast(3,1),contrast(3,2)]
    lower_children=js+ks
    parent=lin((1,coord(-2)),(-1,arm(-1,2)),(1,mean([arm(i,2) for i in range(2)])))
    upper_base=[parent,contrast(2,1)]
    upper_children=[diff(-1,2,3)]+lower_base
    basis=[coord(-2),arm(-1,3),diff(-1,2,3),mean(js),
           mean([arm(i,3) for i in range(3)]),mean(ks),
           lin((F(1,6),contrast(3,2))),
           lin((F(1,6),ks[0]),(F(1,6),ks[1]),(F(-1,3),ks[2])),coord(2)]

    def lift(x):
        return lin(*zip(x,basis))

    for i,c in enumerate(basis):
        for j,d in enumerate(basis):
            assert dot(c,d)==inner(unit(i),unit(j))
        assert lift(A(unit(i)))==reflection(reflection(c,upper_children),upper_base)
        assert lift(B(unit(i)))==reflection(reflection(c,lower_children),lower_base)
        assert read(unit(i))==(dot(c,coord(-2)),dot(c,coord(2)),dot(c,coord(0)))
        assert dot(c,coord(0))==dot(c,coord(1))
    for ell in [4,5,9,37]:
        for keep in [False,True]:
            out=mean([arm(i,ell) if keep else coord(i) for i in range(3)])
            g=lin((1,coord(-2)),(-1,arm(-1,3)),(1,out))
            n=F(5,2)+(F(ell,3*(ell-1)) if keep else F(1,3))
            assert dot(g,g)==dot(g,parent)==n
            fixed=lin((1,coord(-2)),(-1/n,g))
            for col in upper_base+upper_children+lower_base+js+[diff(i,3,ell) for i in range(3)]:
                assert dot(col,fixed)==0
            assert 1-2/n>F(1,4)


    for cap in [3,4,9,37]:
        g=lin((1,coord(-2)),(-1,arm(-1,cap)))
        n=dot(g,g)
        fixed=lin((1,coord(-2)),(-1/n,g))
        assert dot(parent,fixed)==0 and 1-2/n==F(1,2*cap-1)
        assert all(i<0 for i,p in fixed)
        for width in range(3,cap+1):
            assert dot(fixed,diff(-1,2,width))==0


def checks():
    radial_check()
    for i in range(9):
        x=unit(i)
        assert apply(x,'a'*6)==apply(x,'b'*6)==x
        assert read(apply(x,'aaa'))[0]==read(x)[0]
        assert read(apply(x,'bbb'))==read(x)
        assert read(B(x))[0]==read(x)[0]
    assert B(unit(T))==add(unit(T),-2,unit(T))
    for t in (F(i,32) for i in range(-32,33)):
        y=add(unit(e),-1,unit(f))
        x=add(y,t,unit(T))
        assert inner(x,x)==2+t*t/8
        assert apply(x,'bbb')==add(y,-t,unit(T))
        rows=[
            ('',1,-1,F(5,6)-t/16,F(-1,9),(False,True)),
            ('b',1,F(-1,9),F(1,2)+t/16,F(-1,9),(t<=0,False)),
            ('ba',F(1,2)+t/16,-1,F(5,6)+t/16,F(-5,18)+t/48,(False,True)),
            ('bab',F(1,2)+t/16,F(-5,18)+t/48,F(17,32)-17*t/256,F(-4,9)+t/24,(False,False))]
        for word,a,b,a_next,b_next,allowed in rows:
            z=apply(x,word)
            assert read(z)[:2]==(a,b)
            assert (read(A(z))[0],read(B(z))[1])==(a_next,b_next)
            assert guard(z)==allowed
    tie=add(unit(e),1,unit(f))
    assert read(A(tie))[0]==F(1,6) and read(B(tie))[1]==F(1,9)
    assert guard(tie)==guard(apply(tie,'ba'))==(True,True)
    assert guard(A(tie))==(False,False) and guard(B(tie))==(True,False)
    for word,expected in [('aabab',[245,391,432]),('aababbbb',[191,337,432])]:
        z=apply(unit(e),word)
        assert read(z)==(F(27,32),F(11,96),F(-13,96))
        assert z[L]==F(5,32) and inner(z,z)==1
        assert [512*read(apply(z,'a'*i))[0] for i in range(1,4)]==expected
    print("PASS 81 Gram entries, 18 turn columns, 8 fixed-vector tests, 4 width caps")
    print("PASS 260 exact guard rows, tie branches, isolated first-hit pair")


if __name__=="__main__":
    checks()
