from math import isqrt
# Exact integer coefficients a+b*sqrt(7), with the denominator tracked separately.
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def scale(x,c): return (x[0]*c,x[1]*c)
def mul(x,y): return (x[0]*y[0]+7*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def floor7(x,d):
    a,b=x
    k=isqrt(7*b*b)
    return (a+(k if b>=0 else -k-1))//d
def orbit(a,b,n):
    x,y=(a,0),(b,0)
    d=1
    mass=a*a+b*b
    total=[(0,0),(0,0)]
    counts=[(0,0)]
    checks=0
    for _ in range(n):
        xx,yy,xy=mul(x,x),mul(y,y),mul(x,y)
        assert add(xx,yy)==(mass*d*d,0)
        X=sub(scale(x,-3),mul((0,1),y))
        Y=add(mul((0,1),x),scale(y,-3))
        XX,YY=mul(X,X),mul(Y,Y)
        assert add(XX,YY)==(16*mass*d*d,0)
        # 16 times the second row on the next step resolves the cross term:
        # YY = 7 xx + 9 yy - 6 sqrt(7) xy.
        cross=sub(YY,add(scale(xx,7),scale(yy,9)))
        assert cross==scale(mul((0,1),xy),-6)
        # Potential telescoping: alternate signs, and division-free cross identity.
        f0=sub(mul((0,7),sub(yy,xx)),scale(xy,42))
        f1=sub(mul((0,7),sub(YY,XX)),scale(mul(X,Y),42))
        assert sub(f1,scale(f0,16))==scale(mul((0,7),sub(xx,yy)),32)
        new=[]
        for i,v in enumerate((xx,yy)):
            total[i]=add(total[i],v)
            count=floor7(total[i],mass*d*d)
            assert count-counts[-1][i] in (0,1)
            rem=sub(total[i],(count*mass*d*d,0))
            assert floor7(rem,mass*d*d)==0
            new.append(count)
            total[i]=scale(total[i],16)
        counts.append(tuple(new))
        x,y=X,Y
        d*=4
        checks+=8
    return counts,checks
N=1025
c,checks=orbit(1,-1,N)
sw,more=orbit(1,1,N); checks+=more
ev=[tuple(b-a for a,b in zip(c[k],c[k+1])) for k in range(N)]
assert ev[0]==(0,0)
assert all(a+b==1 for a,b in ev[1:])
assert sw==[(b,a) for a,b in c]
# For B paid a block later, same received weight prefix, shifted count,
# and nonnegative remainder strictly less than two. The proof of solvency
# in Lean is not replaced by this count-level check.
l=[(c[k][0],c[max(0,k-1)][1]) for k in range(N+1)]
delays=[tuple(b-a for a,b in zip(l[k],l[k+1])) for k in range(N)]
assert all(x in (0,1) and y in (0,1) for x,y in delays)
assert all(c[k][0]==l[k][0] and c[k][1]-l[k][1] in (0,1) for k in range(N+1))
assert all({0,2}<=set(sum(v) for v in delays[k:k+6]) for k in range(2,N-5))
checks+=N
for a,b in [(0,1),(1,0),(3,-3),(-5,2),(4,7),(17,-19)]:
    _,m=orbit(a,b,64)
    checks+=m
# A pure ± marker is energy one on the orthogonal marker line; full register
# observations are zero for that line, while one advance changes the sign.
# This is an elementary model check; the exact carrier theorem is in Lean.
for n in range(64):
    x,y=(-1)**n,-(-1)**n
    assert x*x==y*y==1 and x!=y
    assert (-1)**(2*n)==1
    checks+=2
print('exact arithmetic loop checks (orbit, delay binary, marker; excluding aggregate assertions):',checks)
print('canonical A,B totals:',*c[-1])
print('delayed B: blanks, singles, doubles:',*[sum(sum(v)==j for v in delays) for j in range(3)])
print('first 24 active', ''.join('A' if a else 'B' for a,b in ev[1:25]))
