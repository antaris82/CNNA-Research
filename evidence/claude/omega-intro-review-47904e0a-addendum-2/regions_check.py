
import random
from fractions import Fraction as F
src = r'''
import random
from fractions import Fraction as F

def solve(n, edges, pin):
    """exact global minimiser of sum (u_x-u_y)^2 with pinned values; returns u, energy"""
    adj=[[] for _ in range(n)]
    for a,b in edges: adj[a].append(b); adj[b].append(a)
    free=[i for i in range(n) if i not in pin]; ix={v:i for i,v in enumerate(free)}
    m=len(free); M=[[F(0)]*(m+1) for _ in range(m)]
    for v in free:
        r=ix[v]; M[r][r]=F(len(adj[v]))
        for w in adj[v]:
            if w in pin: M[r][m]+=pin[w]
            else: M[r][ix[w]]-=1
    for c in range(m):
        p=next(r for r in range(c,m) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        iv=1/M[c][c]; M[c]=[x*iv for x in M[c]]
        for r in range(m):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    u=[pin[i] if i in pin else M[ix[i]][m] for i in range(n)]
    return u, sum((u[a]-u[b])**2 for a,b in edges)

def tree(n,rng): return [(rng.randrange(i),i) for i in range(1,n)]

def path(n,edges,a,b):
    adj=[[] for _ in range(n)]
    for x,y in edges: adj[x].append(y); adj[y].append(x)
    pr={a:None}; st=[a]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in pr: pr[y]=x; st.append(y)
    p=[b]
    while pr[p[-1]] is not None: p.append(pr[p[-1]])
    return p[::-1]

def hull(n,edges,A):
    A=sorted(A); H={A[0]}
    for x in A[1:]: H|=set(path(n,edges,A[0],x))
    return H

def res(n,edges,A,p):
    if p in A: return F(0)
    q={a:F(0) for a in A}; q[p]=F(1)
    return 1/solve(n,edges,q)[1]
'''
exec(src)
rng=random.Random(28122026)
cnt=dict(two=0,zero_iff=0,noninter=0,overlap_total=0,overlap_formula_fails=0,shield=0,rest=0)
for t in range(1500):
    n=rng.randint(6,16); E=tree(n,rng)
    A=set(rng.sample(range(n),rng.randint(1,3))); B=set(rng.sample([x for x in range(n) if x not in A],rng.randint(1,3)))
    g={x:F(rng.randint(-6,6),rng.randint(1,4)) for x in A|B}
    ga={x:g[x] for x in A}; gb={x:g[x] for x in B}
    HA,HB=hull(n,E,A),hull(n,E,B)
    ua,ea=solve(n,E,ga); ub,eb=solve(n,E,gb); uj,ej=solve(n,E,g)
    if HA&HB:
        cnt['overlap_total']+=1
        # any gate-based formula with a shared hull node as gate
        p=min(HA&HB); R=res(n,E,A,p)+res(n,E,B,p)
        if R==0 or ej!=ea+eb+(ua[p]-ub[p])**2/R: cnt['overlap_formula_fails']+=1
        continue
    P=path(n,E,min(A),min(B)); i=max(k for k,x in enumerate(P) if x in HA); j=min(k for k,x in enumerate(P) if x in HB)
    p,q,d=P[i],P[j],j-i
    k=1/(d+res(n,E,A,p)+res(n,E,B,q))
    assert ej==ea+eb+k*(ua[p]-ub[q])**2; cnt['two']+=1
    assert (ej==ea+eb)==(ua[p]==ub[q]); cnt['zero_iff']+=1
    # force the no-interaction case by a constant shift of the B data
    s=ua[p]-ub[q]; g2=dict(ga); g2.update({x:v+s for x,v in gb.items()})
    assert solve(n,E,g2)[1]==ea+eb; cnt['noninter']+=1
    # inert rest: extra free branches anywhere change nothing
    n2=n+8; E2=E+[(rng.randrange(m),m) for m in range(n,n2)]
    u2,e2=solve(n2,E2,g); assert e2==ej and u2[:n]==uj; cnt['rest']+=1
    # shielding: a pinned node inside the bridge separates the two regions exactly
    if d>=2:
        z=P[i+1]; c=F(rng.randint(-5,5)); 
        e3=solve(n,E,{**g,z:c})[1]
        assert e3==solve(n,E,{**ga,z:c})[1]+solve(n,E,{**gb,z:c})[1]; cnt['shield']+=1
print(cnt)

# three point regions on a star: pair coupling alone and in presence of the third
star=[(0,1),(0,2),(0,3)]
pair=lambda i,j,g: solve(4,star,{i:g[i],j:g[j]})[1]
for g in ({1:F(0),2:F(1),3:F(1)},{1:F(0),2:F(1),3:F(5,7)}):
    tri=solve(4,star,g)[1]; S=sum(pair(i,j,g) for i,j in((1,2),(1,3),(2,3)))
    print('star joint',tri,' sum of pair energies',S,' ratio',tri/S)
# coupling entry between terminals 1 and 2
def entry(E,n,A,i,j):
    u,_=solve(n,E,{a:F(1 if a==j else 0) for a in A})
    return sum(u[i]-u[b if a==i else a] for a,b in E if i in(a,b))
print('Lambda_12 without / with third pinned:',entry(star,4,[1,2],1,2),entry(star,4,[1,2,3],1,2))

# reaction of the rest: n extra children of the gate pinned to value m
for k in (0,1,10,100):
    # A={1,2} on star at 0, rest = k further children of 0 pinned to m=3
    E=[(0,i) for i in range(1,3+k)]; g={1:F(0),2:F(1),**{i:F(3) for i in range(3,3+k)}}
    u,e=solve(3+k,E,g) if k<=12 else (None,None)
    RA=F(1,2); val=F(1,2)+ (F(3)-F(1,2))**2/(RA+F(1,k)) if k else F(1,2)
    if e is not None: assert e==val
    print('rest children',k,'energy',val, float(val))
print('limit',F(1,2)+(F(5,2))**2/F(1,2))
# rest pinned at the free value: no reaction for any number
print([solve(3+k,[(0,i) for i in range(1,3+k)],{1:F(0),2:F(1),**{i:F(1,2) for i in range(3,3+k)}})[1] for k in (1,5,12)])
