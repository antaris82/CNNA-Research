from fractions import Fraction as Q
from itertools import product

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def scale(a,x): return tuple(a*v for v in x)
def norm(x): return dot(x,x)

def reflect(x,n): return sub(x,scale(2*dot(n,x)/norm(n),n))
def rotor(x,v):
    r,b,*tail=x
    d=1+v*v; a=(1-v*v)/d; k=2*v/d
    return (a*r-k*b,k*r+a*b,*tail)

def controls(x):
    u,t=x[2:4]; return ((u+t)**2-(u-t)**2)/4

def normal(v): return (Q(1),v,Q(0),Q(0),Q(0),Q(0))
e=(Q(1),Q(0),Q(0),Q(0),Q(0),Q(0))
def forward(x):
    v=controls(x);return reflect(reflect(x,e),normal(v))
def reverse(x):
    v=controls(x);return reflect(reflect(x,normal(v)),e)

grid=[Q(-2),Q(-1),Q(-1,3),Q(0),Q(1,2),Q(1),Q(3)]
counts={'general_state':0,'silent_state':0,'signed_fixed_pair':0,'orientation_nonunique':0,'bank_sector_budget':0,'nonzero_exterior':0}
for r,b,u,t in product(grid,repeat=4):
    for q in [(Q(0),Q(0)),(Q(3,5),Q(-7,4)),(Q(-5),Q(2,7))]:
        x=(r,b,u,t,*q);y=forward(x);z=reverse(x);v=u*t
        assert controls(x)==v and y==rotor(x,v) and z==rotor(x,-v)
        assert norm(y)==norm(x)==norm(z) and reverse(y)==x and forward(z)==x
        assert y[2:]==z[2:]==x[2:]
        counts['general_state']+=1
        if q!=(0,0):counts['nonzero_exterior']+=1
        if t==0:assert y==x==z;counts['silent_state']+=1
for r,u in product(grid,repeat=2):
    if u==0:continue
    t=1/u
    for a,b in product(grid,repeat=2):
        ext=(a,b)
        x=(r,Q(0),u,t,*ext);y=(r,Q(0),u,-t,*ext);quiet=(r,Q(0),u,Q(0),*ext)
        X,Y,Z=forward(x),forward(y),forward(quiet)
        assert X==(0,r,u,t,*ext) and Y==(0,-r,u,-t,*ext) and Z==quiet
        assert norm(sub(x,y))==4*t*t and norm(sub(X,Y))==4*t*t+4*r*r
        assert norm(x)==norm(y)==r*r+u*u+t*t+a*a+b*b
        assert norm(x)==norm(X)==norm(reverse(x));counts['signed_fixed_pair']+=1
        if r!=0:
            assert X!=reverse(x) and X[1]==-reverse(x)[1];counts['orientation_nonunique']+=1
        # Any sector-local isometry in the isolated bank block has unchanged sector energy.
        # With initially zero bank-sector state, every possible signed permutation gives zero.
        for sg in (-1,1):
            assert sg*x[1]==0
            if r!=0:assert sg*x[1]!=X[1]
            counts['bank_sector_budget']+=1
print('Exact Fraction control cases (not a kernel proof):')
for k,v in counts.items():print(k,v)
print('all controls passed')
