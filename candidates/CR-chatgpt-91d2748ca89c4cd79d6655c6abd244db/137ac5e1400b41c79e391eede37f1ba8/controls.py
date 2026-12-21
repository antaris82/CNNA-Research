"""Exact array probes, independent of the Lean implementation."""
from fractions import Fraction as R
from itertools import product
from collections import Counter

count = Counter()
def check(key, ok):
    if not ok:
        raise ArithmeticError(key)
    count[key] += 1

def add(x, y):
    return tuple(a+b for a,b in zip(x,y,strict=True))

def scale(a,x):
    return tuple(a*b for b in x)

def diff(x,y):
    return add(x, scale(-1,y))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def mag(x):
    return dot(x,x)

def rot(q,x):
    return (q[0]*x[0]-q[1]*x[1],q[1]*x[0]+q[0]*x[1])

def adj(q):
    return q[0],-q[1]

def reflect(u,x):
    return diff(x,scale(2*dot(u,x)/mag(u),u))

def phase(q):
    a=R(q)
    return (1-a*a)/(1+a*a),2*a/(1+a*a)

one=phase(0)
ii=phase(1)
zero=(R(0),R(0))
units=[one,ii,adj(ii),scale(-1,one),phase(2),phase(-3),phase(R(1,4)),phase(R(-2,3))]

for q,x in product(units,units):
    for e,axis in [(1,one),(-1,ii)]:
        normal=add(q,scale(e,one))
        if mag(normal):
            y=reflect(normal,reflect(axis,x))
            check("factor",y==rot(q,x))
            check("reverse",reflect(axis,reflect(normal,y))==x)
    check("skew optimum",mag(diff(rot(q,x),scale(q[0],x)))==q[1]**2)
    check("identity gap",mag(diff(rot(q,x),x))==2*(1-q[0]))

for u,v,x in product(units,units,units):
    wedge=diff(scale(dot(x,u),v),scale(dot(x,v),u))
    check("mirror estimate",mag(diff(reflect(u,x),reflect(v,x)))==4*mag(wedge))
    a=scale(R(1,2),add(x,rot(ii,u)))
    b=scale(R(1,2),diff(x,rot(ii,u)))
    c=scale(-1,rot(ii,a))
    d=rot(ii,b)
    check("split",add(a,b)==x and add(c,d)==u)
    check("orthogonal",dot(a,b)+dot(c,d)==dot(a,d)-dot(c,b)==0)
    check("split energy",mag(a)+mag(b)+mag(c)+mag(d)==mag(x)+mag(u))

for s,q,weak,start in product([R(1,5),R(1,2),R(2,3),R(4,5)],units,[False,True],[0,1]):
    a,beta=phase(s)
    r=a*a
    g=r*r
    shape=[(beta,a*beta),(a*beta,beta)]
    def emit(d,k):
        return scale(r**k,shape[d^(weak and k%2)])
    def gram(d,e,t):
        return sum(dot(emit(d,k),rot(t,emit(e,k))) for k in range(2))/(1-g*g)
    # Recover the orthonormal bank coordinates from the two nonorthogonal starts.
    kappa=gram(0,1,one)
    sigma=beta*beta/(1+r)
    check("bank gram",kappa*kappa+sigma*sigma==1 and gram(start,start,q)==q[0])
    x=gram(0,start,q)
    y=(gram(1,start,q)-kappa*x)/sigma
    expected=(4*g*q[1]**2/(1+g)**2 if weak else 0)
    check("off bank",1-x*x-y*y==expected)
    check("real control",(x,y)==rot(q,[(R(1),R(0)),(kappa,sigma)][start]) or (weak and q[1]!=0))
    check("strict escape",(1-x*x-y*y>0)==bool(weak and q[1]))
    for n in range(9):
        lost=2*(1-q[0])
        for k in range(n):
            pulse=emit(start,k)
            lost-=mag(diff(pulse,rot(q,pulse)))
        check("window remainder",lost==2*(1-q[0])*g**n)

for z,w,hand,n in product(units,units+[(R(0),R(0)),(R(2),R(-3))],[-1,1],range(1,10)):
    def time(t,p):
        x,y=p
        return (diff(scale(t[0],x),scale(t[1],y)),add(scale(t[1],x),scale(t[0],y)))
    chain=[(one,scale(-hand,ii))]
    for j in range(1,n):
        chain.append(time(z,chain[-1]))
    chain.reverse()
    empty=(zero,zero)
    shifted=[empty]+chain
    compare=[time(w,p) for p in chain]+[empty]
    err=sum(mag(diff(a,b)) for row,col in zip(shifted,compare,strict=True)
             for a,b in zip(row,col,strict=True))
    check("frequency",R(err,2*n)==(1+mag(w)+(n-1)*mag(diff(z,w)))/n)
    check("unit minimum",mag(w)!=1 or n==1 or (err==4)==(w==z))
    q=phase(2)
    check("character",all(tuple(rot(q,e) for e in p)==time(q if hand==1 else adj(q),p) for p in chain))
    if n==1:
        check("single tick blind",mag(w)!=1 or err==4)

for key in sorted(count):
    print(key,count[key])
print("exact rational checks",sum(count.values()))
