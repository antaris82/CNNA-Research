from fractions import Fraction as Q
def amp(p):
    g=Q(p-1,p**3)
    return 1-8*g*(1-g)
def level(j,m):
    assert 0<=j<=m
    return 1+Q(2*j*(m-j),m)
def read(y,m):
    return sum(c*level(j,m) for j,c in enumerate(y,1))
def excess(y,m):
    return 2*read(y,2*m)-read(y,m)-sum(y)
assert amp(4)==Q(329,512)
count=0
for p in range(2,34):
    a=amp(p)
    q=1-a*a
    assert a>0 and q>0
    for i in range(-8,9):
        for j in range(-8,9):
            x,y=Q(i,7),Q(j,5)
            v1,v2=a*x-q*y,a*y
            out=v1*v1+v2*v2
            e=x*x+y*y
            assert out+q*(x+a*y)**2==e
            assert out==a**4*e+q*(a*x-y)**2
            assert (out==0)==(e==0)
            assert q*(y*y+((x+a*y)-a*y)**2)==q*e
            count+=1
    assert q*((1+a)**2-(1-a)**2)==4*a*q>0
print(count,'two-mode identities, exact')
clock=0
for p in [2,3,4,5,8,16,24,64,100]:
    a=amp(p)
    for m in [1,2,3,6,12,24]:
        y=[]
        last=Q(0)
        for n in range(1,m+1):
            old=excess(y,m)
            y=[(1-a*a)*a**(2*(n-1))]+y
            now=excess(y,m)
            assert now-old==2*sum(y)==2*(1-a**(2*n))
            assert now-old-last==2*y[0]
            last=now-old
            clock+=1
print(clock,'CL104 clock steps, exact')
print('P=4, M=2:',2*amp(4)**2,'times r')
print('P=4, lower bound:',amp(4)**4)
print('P=4, normalized sign contrast:',2*amp(4)*(1-amp(4)**2))
assert 2*amp(4)**2<1<2*amp(5)**2
assert 2*level(2,2)-0 != 5
print('negative controls: sign change and out-of-window failure, PASS')
