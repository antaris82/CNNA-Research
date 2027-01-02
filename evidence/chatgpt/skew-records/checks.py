from fractions import Fraction as Q
from itertools import product
def rot(k,x,y):
    k=Q(k)
    c,s=(1-k*k)/(1+k*k),2*k/(1+k*k)
    return c*x-s*y,s*x+c*y
def step(x,k,a,b,reverse=False):
    l,r,u,v,m,n,A,B=x
    if reverse:
        m,n=rot(-A[0],m,n)
        u,v=rot(-B[0],u,v)
        l,f=rot(-a,l,A[0])
        r,g=rot(-b,r,B[0])
        l,r=rot(-k,l,r)
        return l,r,u,v,m,n,A[1:]+(f,),B[1:]+(g,)
    l,r=rot(k,l,r)
    l,f=rot(a,l,A[-1])
    r,g=rot(b,r,B[-1])
    m,n=rot(f,m,n)
    u,v=rot(g,u,v)
    return l,r,u,v,m,n,(f,)+A[:-1],(g,)+B[:-1]
def energy(x):
    return sum(t*t for t in x[:6]+x[6]+x[7])
q=(0,)*6
x=(1,0,1,0,1,0,q,q)
s=(0,1,-1,2,-2,Q(1,2))
count=0
for k,a,b in product(s,repeat=3):
    y=x
    for _ in range(5):
        z=step(y,k,a,b)
        assert energy(z)==3 and step(z,k,a,b,True)==y
        assert z[-2][1:]==y[-2][:-1] and z[-1][1:]==y[-1][:-1]
        if a==b==1 and y!=x:
            assert z[-2][0]==z[-1][0]==0
        count+=1
        y=z
y=step(x,1,1,2)
z=step(y,1,1,2)
assert (y[3],y[5],z[5],z[-1][1])==(Q(40,41),0,Q(15,17),Q(4,5))
assert step(x,2,1,1)[3:6:2]==(Q(40,41),-Q(15,17))
c,t=rot(Q(1,2),1,0)
assert c*c+t*t==1 and c*c-t*t==Q(-7,25)
print(count,"exact transitions and inverses, two debit controls and sign test passed")
