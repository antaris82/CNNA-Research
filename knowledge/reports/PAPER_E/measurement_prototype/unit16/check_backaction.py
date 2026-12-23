"""Independent finite mode calculations. Run with Python 3.10+ and no packages."""
from fractions import Fraction as F
from decimal import Decimal, localcontext
from itertools import product
from collections import defaultdict, deque

c = F(-3,4)
rho = -c
checks = 0

def check(ok, name):
    global checks
    if not ok:
        raise ArithmeticError(name)
    checks += 1

def dot(x,y):
    # The amplitude of each record of age > 0 is represented in units of sqrt(7).
    return x[0]*y[0]+7*sum(a*b for a,b in zip(x[1:],y[1:],strict=True))

def visit(x):
    return [rho*x[0],x[0]/4]+x[1:]

def reverse(x):
    # Reconstruct the two pre-reflection modes after undoing the age shift.
    a,b = x[:2]
    check(a/4-rho*b==0, "unused armed input")
    return [rho*a+7*b/4]+x[2:]

def flip(mask, age, size, inverse=False):
    # Bit 0 is the first marker. The column of consecutive controlled flips
    # follows the write, or precedes its inverse. Restrict to the live span.
    if age and not inverse:
        mask ^= 1
    for j in (reversed(range(size-1)) if inverse else range(size-1)):
        mask ^= ((mask>>j)&1)<<(j+1)
    if age and inverse:
        mask ^= 1
    return mask

def check_cell():
    for m in range(1,8):
        for age in (0,1,7):
            for mask in range(1<<m):
                check(flip(flip(mask,age,m),age,m,True)==mask, "occupied marker inverse")
    history = [[F(1)]]
    for _ in range(48):
        history.append(visit(history[-1]))
    for t,x in enumerate(history):
        lamp = 7*sum((q*q for q in x[1:]),F(0))
        check(dot(x,x)==1 and x[0]==rho**t and lamp==1-rho**(2*t), "live split")
        for age,q in enumerate(x[1:],1):
            check(q==rho**(t-age)/4, "age coefficient")
        if t:
            check(reverse(x)==history[t-1], "recovery")
        if 3*t<len(history):
            check(1-dot(history[3*t][0:1],history[3*t][0:1])==1-(1-lamp)**3,"tripling")
        # For a=(−3/4), b=sqrt(7)/4 the initially dark output has
        # coefficient vector c*b*(v_t-r). Keep the scalar b^2 rational.
        v = x.copy()
        v[0] -= 1
        leak = c*c*F(7,16)*dot(v,v)
        check(leak==F(63,128)*(1-rho**t), "recombination")
        for w in (F(0),F(1,17),F(1,2),F(9,16),F(1)):
            for m in (1,2,4,7):
                weights = defaultdict(F)
                weights[flip(0,0,m)] += 1-w
                for age,q in enumerate(x):
                    weights[flip(0,age,m)] += w*q*q*(7 if age else 1)
                check(sum(weights.values())==1,"norm")
                total = sum(v*mask.bit_count() for mask,v in weights.items())
                fuel = sum(v*(2*m-mask.bit_count()) for mask,v in weights.items())
                check(fuel+total==2*m and total==m*w*lamp, "reserve")
                check(sum(v for mask,v in weights.items() if mask)==w*lamp,"union")
                for i,j in product(range(m),repeat=2):
                    check(sum(v for mask,v in weights.items() if (mask>>i)&(mask>>j)&1)==w*lamp,
                          "two markers")
            if 3*t<len(history):
                gap = 1-(1-w*lamp)**3-w*(1-history[3*t][0]**2)
                check((gap>0) if t and 0<w<1 else (gap==0), "strict gap and endpoints")
        if t<4:
            print("contacts",t,"L",lamp/2,"sum4",2*lamp,"joint",lamp/2,"dark-port",leak)
    check(history[3][2]!=history[1][1],"age two under renewal")
    check(history[3][2]==F(3,16) and history[1][1]==F(1,4),"age counterexample")

def taps(f,g,d):
    # Each rail has a propagation queue and a register of increasing ages.
    queues=[deque([(F(0),F(0))]*h) for h in d]
    banks=[[],[]]
    saved=F(0)
    incoming=F(0)
    def pairing(items):
        return sum(a*b for a,b in items)
    for i in range(len(f)+sum(d)):
        for k in (0,1):
            q=(f[i][k],g[i][k]) if i<len(f) else (F(0),F(0))
            incoming += q[0]*q[1]
            queues[k].append(q)
            banks[k].insert(0,queues[k].popleft())
            index=d[1-k]
            if i>=index:
                z=banks[k][index]
                j=i-sum(d)
                check(z==((f[j][k],g[j][k]) if j>=0 else (0,0)),"signed arrival")
                saved += z[0]*z[1]
                banks[k][index]=(0,0)
        check(saved+sum(map(pairing,queues+banks))==incoming,"live cross account")
        if i>=sum(d):
            count=i-sum(d)+1
            check(saved==sum(a*b for x,y in zip(f[:count],g[:count]) for a,b in zip(x,y)),
                  "latency-compensated archive")
    check(all(x==(0,0) for z in queues+banks for x in z),"field drained")

def cost():
    with localcontext() as ctx:
        ctx.prec=70
        for num,den in ((3,4),(1,2)):
            r=Decimal(num)/den
            s=(1-r*r).sqrt()
            d=r**3
            k=(1-d*d).sqrt()
            a,b=r*k-s*d,s*k+r*d
            exact=((3*Decimal(3367).sqrt()-27*Decimal(7).sqrt())/256)**2 if num==3 else (
                33-3*Decimal(21).sqrt())/128
            check(abs(a*a-exact)<Decimal('1e-67'),"radical")
            check(abs((a*r+b*s)**2-k*k)<Decimal('1e-67'),"projection")
            print("alpha",r,"target",1-d*d,"minimum dark weight",format(a*a,'.12f'))
            for j in range(-60,61):
                x,y=Decimal(j)/60,(1-(Decimal(j)/60)**2).sqrt()
                p=(x*r+y*s)**2
                check(a*b*(p-k*k)<=k*d*(x*x-a*a)+Decimal('1e-65'), "tangent")
if __name__=="__main__":
    check_cell()
    train=[(F(i-4,9),F(3-2*i,13)) if i%4 else (F(0),F(0)) for i in range(26)]
    for d in ((0,0),(1,3),(4,1),(60,60),(10,110)):
        taps(train,train[::-1],d)
        taps(train,train,d)
    print("rational checks",checks)
    cost()
    print("PASS, including decimal controls",checks)

