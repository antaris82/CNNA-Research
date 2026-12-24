from fractions import Fraction as Q
from itertools import product

def require(test, label):
    if not test: raise ArithmeticError(label)
def ge0(a,b):
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    if a>=0:return a*a>=7*b*b
    return 7*b*b>=a*a

def floor(a,b):
    lo,hi=-1,1
    while ge0(a-hi,b):hi*=2
    while not ge0(a-lo,b):lo*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if ge0(a-m,b):lo=m
        else:hi=m
    return lo

# Independent exact cumulative-floor realization of the native CL288 weight orbit.
x,y=Q(1),Q(0); aa,bb=Q(0),Q(0); A=[];B=[]
eta=Q(81,337)
for k in range(32):
    v=x*y
    pa=floor(Q(k,2),aa);pb=floor(Q(k,2),bb)
    ea=floor(Q(k,2)+eta/2,aa+eta*v)
    eb=floor(Q(k,2)+eta/2,bb-eta*v)
    ta=floor(Q(k+1,2),aa+v);tb=floor(Q(k+1,2),bb-v)
    A.append((ea-pa,ta-ea));B.append((eb-pb,tb-eb))
    require(all(i in (0,1) for i in (*A[-1],*B[-1])),'binary contacts')
    require(sum(A[-1])+sum(B[-1])==int(k>0),'same block exclusive')
    aa+=v;bb-=v
    x,y=(-3*x-7*y)/4,(x-3*y)/4

rows=[]; total=0; mixed=0; extra_count=0; isolated=0
for i,j,eA,lA,eB,lB,extraA,extraB in product(range(32),range(32),[0,1],[0,1],[0,1],[0,1],[0,1],[0,1]):
    a=bool(eA*A[i][0] or lA*A[i][1]); b=bool(eB*B[j][0] or lB*B[j][1])
    s=int(a and b); o=int((a or extraA) and (b or extraB)); added=int(not s and o)
    bg=int(extraA or extraB); diff=int(i!=j)
    require(o==s+added and s<=diff and added<=bg and o<=diff+bg,'finite budget')
    # For equal arm radii rho/2 and exact signal times, a shared closed window
    # exists iff the reference separation is at most rho (on two live arms).
    for rho in [Q(0),Q(1,2),Q(1),Q(2)]:
        near=abs(i-j)<=rho; live=not s or near
        if live:
            require(o<=int(diff and near)+bg,'risk budget')
            if rho<Q(1):require(s==0 and o<=bg,'strict unit-step separation')
            isolated+=1
    rows.append((a,b))
    total+=o;mixed+=s;extra_count+=added
require(A[3][0]==1 and B[2][1]==1,'adjacent boundary example')
# Closed windows at equality: h=5/2, times 3 and 2, both radii 1/2.
require(abs(Q(3)-Q(5,2))==abs(Q(2)-Q(5,2))==Q(1,2),'boundary overlap')
print('Exact native orbit: 32 blocks, 65536 gate/mask/extra fixtures; observed',total,'signals',mixed,'added',extra_count)
print('Admissible closed-window fixtures',isolated,'; equality allows A from block 3 and B from block 2')
sets=[rows,rows[::19],[(False,False)],[(True,False),(False,True)],[(True,True)],[]]
nchecks=0
for gs,qA,qB,eA,eB in product(sets,[Q(0),Q(1,7),Q(1)],[Q(0),Q(2,9),Q(1)],[Q(0),Q(3,5),Q(1)],[Q(0),Q(4,5),Q(1)]):
    N=len(gs); cA=sum(a for a,b in gs);cB=sum(b for a,b in gs);cAB=sum(a and b for a,b in gs)
    u=(1-qA)*eA;v=(1-qB)*eB
    pA=qA*N+u*cA;pB=qB*N+v*cB
    pAB=sum((qA+u*a)*(qB+v*b) for a,b in gs)
    corrected=pAB+qA*qB*N-qB*pA-qA*pB
    require(corrected==u*v*cAB and (pA-qA*N)==u*cA and pB-qB*N==v*cB,'loss factor')
    require(corrected*cA*cB==cAB*(pA-qA*N)*(pB-qB*N),'cross ratio')
    if N and cA and cB and u and v:
        normalized=Q(corrected*N,(pA-qA*N)*(pB-qB*N))
        require(normalized==Q(cAB*N,cA*cB),'normalized ratio')
    nchecks+=1
print(nchecks,'exact background/loss fixtures including empty list and zero factors')
# Conditional independence is not implied by equal marginals: perfectly
# correlated Bernoulli extras have joint q, not q^2 on a dark gate.
q=Q(1,7)
require(q!=q*q,'correlated background counterexample')
# Original printed ratios are separate acquisitions; only arithmetic here.
pA=Q(94800,5570000);pB=Q(63800,5860000);pAB=Q(4,17145000);q=Q(9,10**6)
print('spacelike ratio',float(pAB/(pA*pB)),'conditional background prediction',float(q*(pA+pB)-q*q),'expected triples',float((q*(pA+pB)-q*q)*17145000))
print('timelike ratio',float(Q(4,18345000)/(Q(99000,6130000)*Q(62200,6100000))))
print('PASS: finite mathematical controls, no raw laboratory time series')
