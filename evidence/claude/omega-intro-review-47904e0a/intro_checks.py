"""Claude: finite exact checks for the Omega introduction review (own model, Fractions)."""
from fractions import Fraction as F
import itertools
def solve(A,b):
    n=len(A); M=[r[:]+[x] for r,x in zip(A,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0); M[i],M[p]=M[p],M[i]; q=M[i][i]; M[i]=[x/q for x in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0: f=M[r][i]; M[r]=[x-f*y for x,y in zip(M[r],M[i])]
    return [r[-1] for r in M]
def response(V,E,g):            # E: dict (u,v)->conductance
    I=[v for v in V if v not in g]; ix={v:i for i,v in enumerate(I)}; A=[[F(0)]*len(I) for _ in I]; b=[F(0)]*len(I)
    for (u,v),c in E.items():
        for x,y in((u,v),(v,u)):
            if x in ix:
                A[ix[x]][ix[x]]+=c
                if y in ix: A[ix[x]][ix[y]]-=c
                else: b[ix[x]]+=c*g[y]
    s=solve(A,b) if I else []; U={**g,**dict(zip(I,s))}; return U,sum(c*(U[u]-U[v])**2 for (u,v),c in E.items())
star={('c',i):F(1) for i in(1,2,3)}; V=['c',1,2,3]
U,E1=response(V,star,{1:F(0),2:F(1)}); W,E2=response(V,star,{1:F(0),2:F(1),3:F(1)}); gap=sum((W[u]-U[u]-W[v]+U[v])**2 for u,v in star)
print('star',E1,E2,'gap',gap); assert (E1,E2)==(F(1,2),F(2,3)) and gap==E2-E1
# binary piece of a directed tree; conductance l**height. Shifting the piece by one level multiplies all conductances by l:
# same minimizer, energy times l. But it is not the unit network: terminal response differs.
def piece(h0,l,b=2,d=3):
    E={}; V=[()]
    for k in range(d):
        for w in itertools.product(range(b),repeat=k):
            for c in range(b): E[(w,w+(c,))]=l**(h0+k); V.append(w+(c,))
    return V,E
g={():F(0),(0,0,0):F(1),(1,1):F(3)}
for l in(F(1),F(2),F(1,3)):
    a=response(*piece(0,l),g); b=response(*piece(1,l),g); assert a[0]==b[0] and b[1]==l*a[1]; print('lambda',l,'same potential after a height shift, energy factor',b[1]/a[1],'| potential at first child',a[0][(0,)])
