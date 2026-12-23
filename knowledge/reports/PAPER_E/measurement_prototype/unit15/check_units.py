"""Independent finite checks on mode coordinates with exact rational arithmetic."""
from fractions import Fraction as F
from itertools import product

c = F(-3,4)
f, l = c**3, -c
w = 1063

def require(test, label):
    if not test:
        raise ArithmeticError(label)

def dot(x,y):
    # The last pair uses residual amplitudes divided by sqrt(1063).
    return sum(a*b*t for a,b,t in zip(x,y,[1]*6+[w,w],strict=True))

def gate(x):
    y=list(x)
    for i in [0,1]:
        a,b,d=3-i,5-i,6+i
        step=x[i]-f*x[a]-l*x[b]-F(w,64)*x[d]
        y[i]-=step
        y[a]+=f*step
        y[b]+=l*step
        y[d]+=step/64
    return tuple(y)

def check_gate():
    I=[tuple(F(i==j) for j in range(8)) for i in range(8)]
    tests=I+[tuple(map(F,[3,-1,2,-2,-4,3,-2,7]))]
    for x in tests:
        require(gate(gate(x))==x,"inverse")
        for y in tests:
            require(dot(x,y)==dot(gate(x),gate(y)),"cross pairing")
    packet=tuple(map(F,[1,-1,0,0,0,0,0,0]))
    require(gate(packet)==(0,0,-f,f,-l,l,F(1,64),F(-1,64)),"actual signs")
    print("splitter: 9 inverse tests and 81 pairings, including occupied auxiliaries")

def rotate(q):
    # Store a normalized control as (a,b/sqrt(7)).
    a,t=q
    return c*a+F(7,4)*t, c*t-a/4

def charge(q):
    a,t=q
    return a*a+7*t*t

def source():
    z=(F(1),F(0))
    pilots=[]
    signs=[]
    for i in range(97):
        require(charge(z)==1,"port norm")
        if i:
            require(0<z[0]**2<1,"nontrivial phase")
        pilots.append(z)
        nxt=rotate(z)
        signs.append(7*z[1]*nxt[1]>0)
        z=nxt
    require(signs[:5]==[False]*4+[True],"pilot 0 to 4")
    dist=charge(tuple(x-y for x,y in zip(pilots[1],pilots[4])))
    demands=[2*l*l,2,6]
    require(dist==F(7,8),"pilot chord")
    require([d-dist for d in demands]==[F(1,4),F(9,8),F(41,8)],"source")
    require((demands[0]-1)/8==F(1,64),"leakage")
    print("source: squared chord",dist,"late, packet, joint excess",*(d-dist for d in demands))
    return pilots

def signed():
    # Test positive quadratic observations from two real linear amplitudes.
    r=range(-3,4)
    for a,b,c0,d in product(r,repeat=4):
        def y(t):
            return (a+b*t)**2+(c0+d*t)**2
        require(y(1)+3*y(0)==3*y(F(1,2))+y(F(-1,2)),"midpoint")
    def lamp(t,g):
        dose=F(3,4)*(1+t*t)
        x=min(F(1),max(F(0),g*(dose-1)))
        return x*(2-x)
    T=(-F(1,2),F(1,2),F(1))
    for gain in [F(1,10),F(1),F(2),F(7)]:
        vals=[lamp(t,gain) for t in T]
        require(vals[:2]==[0,0] and vals[-1]>0,"H12 inputs")
        # A quadratic with the best possible error on these three scalar data.
        require(max(abs(F(4,5)*vals[-1]*t*t-v) for t,v in zip(T,vals))==vals[-1]/5,"floor")
    print("receiver: 2401 quadratic tests, 4 gains, scalar error at saturation 1/5")

def lamp_sum(z,e,n):
    # Enumerate sectors. Lateral ages are distinct. A full contact moves
    # only residual Ready mass. Each old age advances at every contact.
    a,t=z
    total=lit=0
    for bits in product(range(2),repeat=n):
        weight=F(1)
        ready=1-e
        ages=[e]
        for j in bits:
            weight*=7*t*t if j else a*a
            ages=[ready if j else F(0)]+ages
            if j:
                ready=F(0)
        require(ready+sum(ages)==1,"cell balance")
        total+=weight
        lit+=weight*sum(ages)
    require(total==1,"product preparation")
    return lit

def bank(pilots):
    s=F(1,4)
    q,r=rotate((c,s)),rotate((c,-s))
    require(q==(1,0) and r[0]==F(1,8),"phase reversal")
    require(7*r[1]**2==F(63,64),"constructive")
    require(7*(r[1]**2-s*s)==c*c-r[0]**2==F(35,64),"reserve debit")
    require((r[1]/s)**2==F(9,4),"gain")
    require(7*rotate((c,F(0)))[1]**2==F(63,256),"no signal")
    print("port: visible 7/16 -> 0 or 63/64, signed test gain 9/4, no signal 63/256")
    count=0
    for z in [q,r]+pilots[:9]:
        for e,n in product([F(0),F(1,3),F(3,4),F(1)],range(7)):
            value=lamp_sum(z,e,n)
            require(value==1-(1-e)*z[0]**(2*n),"overlap")
            if n==2:
                x=7*z[1]**2
                require(value==e+(1-e)*x*(2-x),"contact")
            count+=1
    require(lamp_sum(r,0,2)==F(4095,4096),"two factors")
    # Weights are sufficient for this extra family of normalized controls.
    for j in range(65):
        e=F(j,64)
        require(e+(1-e)*e*(2-e)==1-(1-e)**3,"cubic")
        if 0<e<1:
            require(e<1-(1-e)**2<1-(1-e)**3<1,"resource count")
    print("bank:",count,"sums of 0..6 controls, 65 cubic samples including endpoints")

if __name__=="__main__":
    check_gate()
    bank(source())
    signed()
    print("PASS exact finite coordinate checks")

