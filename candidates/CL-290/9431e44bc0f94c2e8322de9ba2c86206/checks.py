from fractions import Fraction as F
from itertools import product
count=0
def check(x):
    global count
    assert x
    count+=1
def moments(w, p):
    return sum(w),sum(a*b for a,b in zip(w,p)),sum(a*b*b for a,b in zip(w,p))
def width(A,M,Q): return A*Q-M*M
for ws in product(range(3),repeat=6):
    f,g=tuple(map(F,ws[:3])),tuple(map(F,ws[3:]))
    J=tuple(map(F,range(3)))
    A,h,q= moments(f,J);B,k,r=moments(g,J); E=A+B
    W0=width(E,h-k,q+r)
    for m,n in product(range(5),repeat=2):
        _,M,Q=moments(f,tuple(j+m for j in J))
        _,N,R=moments(g,tuple(-j-n for j in J))
        W=width(E,M+N,Q+R)
        check(M+N==h-k+m*A-n*B)
        check(W==W0+2*(m+n)*(A*k+B*h)+(m+n)**2*A*B)
        check(W>=W0+(m+n)**2*A*B)
        _,M2,Q2=moments(f,tuple(j+n for j in J))
        _,N2,R2=moments(g,tuple(-j-m for j in J))
        check(W==width(E,M2+N2,Q2+R2))
        if A==B:check(M+N==h-k+(m-n)*B)
    if A and B:
        for p,t in product([(F(-2),F(1,2),F(7)),(F(3),F(1),F(-4)),(F(0),F(0),F(1))],repeat=2):
            _,M,Q=moments(f,p);_,N,R=moments(g,t)
            u,v=M/A,N/B
            C=sum(w*(y-u)**2 for w,y in zip(f,p))
            D=sum(w*(y-v)**2 for w,y in zip(g,t))
            check(width(E,M+N,Q+R)==E*(C+D)+A*B*(u-v)**2)
            check(width(E,M+N,Q+R)>=A*B*(u-v)**2)
            e=F(1,3); d=max(F(0),u-v-2*e)
            if d>0:check(width(E,M+N,Q+R)>=A*B*d*d)
for a,b,u,v in product([F(0),F(1,3),F(1),F(3)],repeat=4):
    inv=lambda x,y:(x+y)**2-(x-y)**2
    check(inv(a+u,b+v)-inv(a,b)==4*(b*u+a*v+u*v))
    if b*u>0:check(inv(a+u,b)>inv(a,b))
    check(inv(a+u,a)==(2*a)**2+4*a*u)
# Positive rational rest root examples: e=1, choose r rational >=1, d=(r²-1)/2.
for r in [F(k,7) for k in range(7,40)]:
    e=F(1);d=(r*r-e*e)/(2*e)
    check((e+d-r)*(e+d+r)==d*d)
    check(0<=e+d-r<=d*d/(2*e))
print('EXACT_RATIONAL_CHECKS',count,'PASS')
