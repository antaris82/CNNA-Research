from math import sqrt,pi,cos,acos
from itertools import groupby

def nonnegative(x, y):
    if x>=0:
        return y>=0 or x*x>=7*y*y
    return y>=0 and 7*y*y>=x*x

def source(n):
    x,b,d=1,0,1
    for _ in range(n):
        yield x,b,d
        x,b,d=-3*x-7*b,x-3*b,4*d

def tick(r,t,c,w,e):
    y,z=r+c*w[0],t+c*w[1]
    ge=nonnegative(y-e,z)
    return y-ge*e,z,int(ge)

def exact(n):
    out=[]
    rp=[(0,0),(0,0)]
    for k,(x,b,d) in enumerate(source(n)):
        assert x*x+7*b*b==d*d
        e=674*d*d
        pulses=[]
        for i,sig in enumerate([1,-1]):
            r,t=rp[i]
            w=(d*d,2*sig*x*b)
            coarse=tick(r,t,337,w,e)
            r,t,p=tick(r,t,81,w,e)
            r,t,q=tick(r,t,256,w,e)
            assert coarse==(r,t,p+q)
            assert nonnegative(r,t) and not nonnegative(r-e,t)
            assert t==337*sig*b*(x-3*b)
            rp[i]=16*r,16*t
            pulses.extend((p,q))
        assert sum(pulses)==int(k!=0)
        assert tuple(sum(v) for v in zip(*rp))==(16*e,0)
        out.append('aAbB'[pulses.index(1)] if k else '-')
    return ''.join(out)

theta=acos(-0.75)
omega=2*theta
period=2*pi
widths=[theta,acos(sqrt(7)/2-0.75)]
def event(p,t):
    return p+int(cos(t)>cos(widths[p]))-int(cos(t+omega)>cos(widths[1-p]))
def edges(p,t):
    return [(s*widths[p]-t)%period for s in (-1,1)]+[(s*widths[1-p]-t-omega)%period for s in (-1,1)]
def pair(lag):
    total=0
    for p in (0,1):
        q=(p+lag)%2
        ends=sorted([0,period]+edges(p,0)+edges(q,lag*omega))
        for a,b in zip(ends,ends[1:]):
            if b-a<1e-12:continue
            u=(a+b)/2
            x,y=event(p,u),event(q,u+lag*omega)
            assert x in (0,1) and y in (0,1)
            total+=(b-a)*x*(1-y)
    return total/(2*period)

N=2048
word=exact(N+1)
print("silent -, early a/b, late A/B")
print(word[:100])
labels=word[1:].upper()
print("N",N,"counts",[(c,word.count(c)) for c in "aAbB"])
print("longest same channel",max(len(list(g)) for _,g in groupby(labels)))
d=[0]
for k,c in enumerate(labels,1):
    assert (c=='A')==event(k%2,(2*k-1)*theta)
    d.append(d[-1]+(1 if c=='A' else -1))
print('max |2 N_A - width| across all intervals',max(d)-min(d))
assert max(d)-min(d)<4
print("lag exact_AB_pairs eligible_pairs analytic_AB_rate analytic_centered_AA")
for j in [0,1,2,3,4,5,6,7,8,10,12,13,26,100]:
    n=sum(x=='A' and y=='B' for x,y in zip(labels,labels[j:]))
    v=pair(j)
    print(j,n,N-j,format(v,'.12f'),format(0.25-v,'.12f'))

def mean_floor(c,r):
    assert -1<c-r and c+r<2
    def ge(t):
        return acos(min(1,max(-1,(t-c)/r)))/pi
    return -1+ge(0)+ge(1)
def early_rates(h):
    r0=1/sqrt(7)
    r=sqrt(1/7-h/4+h*h/4)
    a=b=0
    for p in (0,1):
        q=p/2-3/(4*sqrt(7))
        a+=mean_floor(q+h/2,r)-mean_floor(q,r0)
        b+=mean_floor(-q+h/2,r)-mean_floor(-q,r0)
    return a/2,b/2
print("early asymptotic A,B",early_rates(81/337))
print("checks h=0, h=1",early_rates(0),early_rates(1))
