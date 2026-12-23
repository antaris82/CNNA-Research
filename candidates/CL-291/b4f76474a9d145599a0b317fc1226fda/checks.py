from fractions import Fraction as Q
import random

r = random.Random(2912026)
zero = Q(0), Q(0)
checks = 0
def test(x):
    global checks
    assert x
    checks += 1

def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1]

def inv(a):
    return a[0],-a[1]

def unit(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)

def get(x,j):
    return x.get(j,zero)

def clean(x):
    return {j:z for j,z in x.items() if z!=zero}

def layer(x,z,d,w):
    x=dict(x)
    for j in range(-w,w+1):
        k=j+d
        a,b=get(x,j)[0],get(x,k)[1]
        u,v=mul(z,(a,b))
        x[j]=(u,get(x,j)[1])
        x[k]=(get(x,k)[0],v)
    return clean(x)

def layer_inverse(x,z,d,w):
    x=dict(x)
    for j in range(w,-w-1,-1):
        k=j+d
        u,v=mul(inv(z),(get(x,j)[0],get(x,k)[1]))
        x[j]=(u,get(x,j)[1])
        x[k]=(get(x,k)[0],v)
    return clean(x)

def word(x,z,v,w):
    return layer(layer(x,(-z[1],z[0]),0,w),(v[1],-v[0]),-1,w)

def back(x,z,v,w):
    return layer_inverse(layer_inverse(x,(v[1],-v[0]),-1,w),(-z[1],z[0]),0,w)

def evolve(x,z,v):
    def channels(j):
        return mul(v,(mul(z,get(x,j-1))[0],mul(z,get(x,j))[1]))
    J=max([abs(j) for j in x]+[0])+1
    return clean({j:(channels(j)[0],channels(j+1)[1]) for j in range(-J,J+1)})

def address(j):
    return 2*j if j>=0 else -2*j-1

def energy(x):
    return sum(a*a+b*b for a,b in x.values())

def tail(x,l):
    return energy({j:z for j,z in x.items() if address(j)>=l})

def distance(x,y):
    return energy({j:tuple(a-b for a,b in zip(get(x,j),get(y,j))) for j in set(x)|set(y)})

for j in range(-80,81):
    test(abs(j)<=address(j))
    test(abs(j)<=1+abs(j-1))
    test(abs(j)<=1+abs(j+1))
    test((address(j)//2 if address(j)%2==0 else -(address(j)+1)//2)==j)
for _ in range(180):
    z,v=[unit(Q(r.randint(-8,8),r.randint(1,8))) for _ in range(2)]
    x=clean({j:(Q(r.randint(-4,4),r.randint(1,5)),Q(r.randint(-4,4),r.randint(1,5))) for j in range(-6,7)})
    y=clean({j:(Q(r.randint(-4,4),r.randint(1,5)),Q(r.randint(-4,4),r.randint(1,5))) for j in range(-6,7)})
    global_out=evolve(x,z,v)
    test(global_out==word(x,z,v,8))
    test(energy(global_out)==energy(x))
    test(back(global_out,z,v,8)==x)
    for w in range(0,8):
        wx=word(x,z,v,w)
        test(energy(wx)==energy(x))
        test(back(wx,z,v,w)==x)
        test(distance(wx,word(y,z,v,w))==distance(x,y))
        for j in range(-w+1,w):
            test(get(wx,j)==get(global_out,j))
        first=layer(x,(-z[1],z[0]),0,8)
        test(distance(wx,global_out)<=8*(tail(x,w)+tail(first,w)))
        for d,rot in ((0,z),(-1,v)):
            L=layer(x,rot,d,w)
            test(layer_inverse(L,rot,d,w)==x)
            test(layer(L,inv(rot),d,w)==x)
            test(distance(L,layer(x,rot,d,8))<=4*tail(x,w))
    cut=r.randrange(0,5)
    x=clean({j:z for j,z in x.items() if abs(j)<=cut})
    y=x
    for n in range(1,5):
        y=evolve(y,z,v)
        test(all(abs(j)<=cut+n for j in y))
    test(y==word(word(word(word(x,z,v,12),z,v,12),z,v,12),z,v,12))
print(f"{checks} exact rational predicates PASS; 180 independently generated finite support inputs, unit rotors, nested windows, inverse, energy and tail bounds.")
