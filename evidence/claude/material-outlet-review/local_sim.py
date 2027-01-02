from fractions import Fraction as Q
import itertools, random
# 1. material outlet, squares and loaded inputs, independent of the author's controls
L2=Q(1); tot=Q(0); dep=[]
for n in range(12):
    d=Q(7,16)*L2; dep.append(d); tot+=d; L2*=Q(9,16)
    assert d==Q(7,16)*Q(9,16)**n and tot+L2==1
print('deposits',[round(float(x),4) for x in dep[:4]],'rest after 12',float(L2))
# 2. optical factor of the ancestor family: 0<l<1/(p+1)
worst=min((1-2*Q(1,p+1))**2 for p in range(2,50))
print('lower bound of the retained share for p>=2:',worst)
# 3. local adaptive stations: random saturating/quenching rules on single pulses
random.seed(4)
def station(amps,th,gain,quench,recover,x0):
    x,armed,ev=x0,1.0,0
    for a in amps:
        x+=gain*armed*a*a
        if x>=th: ev+=1; armed*=quench; x=0.0
        else: armed=min(1.0,armed+recover)
    return ev
cnt=dict(none=0,A=0,B=0,both=0); mism=0
for _ in range(200000):
    c2=random.random(); a,b=c2**.5,(1-c2)**.5
    pa=[random.random(),random.uniform(.5,2),random.random(),random.random()*.3,random.random()*.2]
    pb=[random.random(),random.uniform(.5,2),random.random(),random.random()*.3,random.random()*.2]
    ea=station([a]+[0]*5,*pa)>0; eb=station([b]+[0]*5,*pb)>0
    alone=(pa[4]+pa[1]*c2>=pa[0], pb[4]+pb[1]*(1-c2)>=pb[0])
    mism+=(ea,eb)!=alone
    cnt['both' if ea and eb else 'A' if ea else 'B' if eb else 'none']+=1
print('independent stations',cnt,'mismatch with single-station prediction',mism)
# 4. complementary thresholds for two stations
one=0;freq=0;N=200000;c2=0.3
for _ in range(N):
    u=random.random(); A=u<c2; B=(1-u)<=1-c2
    one+=A!=B; freq+=A
print('complementary: exactly one',one,'of',N,'share A',freq/N,'for C^2 =',c2)
# 5. three stations: all 0/1 rules on the intensity grid k/m, dark rule fixed to 0
def solutions(m):
    n=0
    spl=[t for t in itertools.product(range(m+1),repeat=3) if sum(t)==m]
    for bits in itertools.product((0,1),repeat=3*m):
        R=[(0,)+bits[i*m:(i+1)*m] for i in range(3)]
        if all(R[0][x]+R[1][y]+R[2][z]==1 for x,y,z in spl): n+=1
    return n
print('three stations, number of admissible rules on grid m:',{m:solutions(m) for m in (2,3,4,5,6)})
def sol2(m):
    return sum(all((0,)+b[:m] and ((0,)+b[:m])[x]+((0,)+b[m:])[m-x]==1 for x in range(m+1)) for b in itertools.product((0,1),repeat=2*m))
print('two stations:',{m:sol2(m) for m in (2,3,4,5,6)})
