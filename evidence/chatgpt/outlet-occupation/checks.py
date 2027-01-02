from fractions import Fraction as Q
from itertools import product
from random import Random

def rotate(k,x,y):
    k=Q(k)
    return ((1-k*k)*x-2*k*y)/(1+k*k),(2*k*x+(1-k*k)*y)/(1+k*k)

def move(r,params,reverse=False):
    k,a,b=params
    x,y,*rails=r
    u,v=rails[:12],rails[12:]
    if reverse:
        x,u[0]=rotate(-a,x,u[0])
        y,v[0]=rotate(-b,y,v[0])
        x,y=rotate(-k,x,y)
        return [x,y]+u[1:]+u[:1]+v[1:]+v[:1]
    x,y=rotate(k,x,y)
    x,u[-1]=rotate(a,x,u[-1])
    y,v[-1]=rotate(b,y,v[-1])
    return [x,y]+u[-1:]+u[:-1]+v[-1:]+v[:-1]

def norm(x):return sum(u*u for u in x)
def supply(x,y,b,sgn):
    return [rotate(sgn*(x[j]**2+y[j]**2),*w) for j,w in zip((2,14),b)]
def run(t,c):
    x,y,z=t
    u,v=move(x,c),move(y,c)
    return u,v,supply(u,v,z,1)
def undo(t,c):
    x,y,z=t
    return move(x,c,True),move(y,c,True),supply(x,y,z,-1)

r=Random(235)
def row():return [Q(r.randrange(-4,5),7) for _ in range(26)]
values=[0,1,-1,2,-2,Q(1,2)]
count=0
for c in product(values,repeat=3):
    t=(row(),row(),[(Q(1),Q(1,100)),(Q(2),Q(-1,3))])
    assert run(undo(t,c),c)==t
    for i in range(5):
        old=t
        t=run(old,c)
        assert undo(t,c)==old
        for pre,post in zip(old[:2],t[:2]):
            assert norm(pre)==norm(post)
            for j in (2,14):
                assert norm(post[j:j+i+2])==norm(pre[j:j+i+1])+post[j]**2
        for pre,post in zip(old[2],t[2]):
            assert norm(pre)==norm(post)
        count+=1
for k in values:
    t=([1,0]+[0]*24,[0,1]+[0]*24,[(1,0),(1,0)])
    x,y,z=run(t,(k,1,1))
    assert z==[(0,1),(0,1)]
    weights={}
    for i,j in product((2,14),repeat=2):
        weights[i,j]=x[i]**2*y[j]**2
    assert sum(weights.values())==1
    split=weights[2,14]+weights[14,2]
    for station in (2,14):
        result=0
        for pair,w in weights.items():
            state=(1,0)
            for pos in pair:
                if pos==station:
                    state=rotate(1,*state)
            result+=w*state[1]**2
        assert result==split
    if k==2:
        assert split==Q(337,625) and weights[2,2]==weights[14,14]==Q(144,625)
print(count,"forward and inverse common-supply steps, 216 inverse-first tests, six sector comparisons passed")
