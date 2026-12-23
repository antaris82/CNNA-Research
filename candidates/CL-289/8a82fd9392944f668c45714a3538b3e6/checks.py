from fractions import Fraction as F
import random

def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(r,x):return tuple(r*a for a in x)
def sub(x,y):return add(x,scale(-1,y))
def norm(x):return sum(t*t for t in x)
def mul(u,v):return (u[0]*v[0]-u[1]*v[1],u[1]*v[0]+u[0]*v[1])
def inv(u):return (u[0],-u[1])
def phase(t):return ((1-t*t)/(1+t*t),2*t/(1+t*t))
def step(a,q,u,x,w):return mul(u,sub(scale(a,x),scale(q,w))),add(scale(q,x),scale(a,w))

rng=random.Random(289)
count=0
def ck(v):
    global count
    assert v
    count+=1
rotors=[(F(11753,15625),F(-10296,15625))]
rotors+= [phase(F(i,j)) for j in range(2,18) for i in range(-j+1,j) if i]
for a,q in rotors:
    ck(q!=0 and a>0 and a*a+q*q==1)
    h2=norm(sub((a,q),(F(1),F(0))))
    ck(h2==2*(1-a));ck(a*h2<=q*q)
    ck((1-a)**2<=q*q*(1-a))
    for k in range(12):
        u=phase(F(rng.randint(-6,6),7))
        x0=scale(F(rng.randint(0,5),3),phase(F(rng.randint(-4,4),5)))
        E=norm(x0);x=x0;S=B=Y=F(0)
        n=k
        for j in range(n):
            # finite exact prescribed turns, with both signs and varying phase
            v=mul(u,phase(F(rng.randint(-4,4),7)))
            wanted=mul(v,x)
            w=scale(1/q,sub(scale(a,x),mul(inv(u),wanted)))
            z,y=step(a,q,u,x,w)
            c=norm(sub(u,v))
            ck(z==wanted);ck(norm(z)==E);ck(norm(y)==norm(w))
            ck(q*q*norm(w)==((1-a)**2+a*c)*E)
            S+=c;B+=norm(w);Y+=norm(y);x=z
        upkeep=n*(1-a)**2*E/(q*q)
        extra=a*S*E/(q*q)
        K=S/h2;T=n*h2
        ck(B==upkeep+extra);ck(Y==B)
        ck(extra<=K*E);ck(upkeep<=T*E);ck(B<= (K+T)*E)
        end=x;release=F(0)
        for t in range(1,9):
            x,y=step(a,q,u,x,(F(0),F(0)))
            release+=norm(y)
            ck(norm(x)==a**(2*t)*E)
            ck(release==E*(1-a**(2*t)))
            ck(Y+release+norm(x)==B+E)
# Unscaled full-chord turn: cost is unbounded on this algebraic positive rational refinement.
prev=F(0)
for k in range(2,20):
    a,q=phase(F(1,k));u=(a,q);v=scale(-1,u)
    extra=a*norm(sub(u,v))/(q*q)
    ck(extra>prev);prev=extra
print(f'{count} exact rational predicates passed; one exact native P=5 rotor and generic rational unit rotors of both orientations, including zero banks, empty prefixes and unscaled-turn negative control.')
