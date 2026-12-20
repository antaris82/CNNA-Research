from fractions import Fraction as Q
import functools
import json
import math
import platform

def rho(q): return Q(q-1,q)
def R(p): return (p,)
def G(p,r): assert p<r; return (p,r)
def clean(x): return {k:v for k,v in x.items() if v}
def add(x,y,t=Q(1)):
    z=x.copy()
    for k,v in y.items(): z[k]=z.get(k,Q(0))+t*v
    return clean(z)
def scale(x,t): return clean({k:v*t for k,v in x.items()})
@functools.lru_cache(None)
def r_g(s,p,r):
    return (min(s,p)-Q(min(s,r)*p,r))/(rho(max(s,r))*rho(max(p,s)))
@functools.lru_cache(None)
def gram(x,y):
    if len(x)==len(y)==1: return Q(min(x[0],y[0]))/rho(max(x[0],y[0]))
    if len(x)==1: return r_g(x[0],*y)
    if len(y)==1: return r_g(y[0],*x)
    p,r=x;s,t=y
    return r_g(s,p,r) if r<=t else r_g(p,s,t)
def dot(x,y):
    return sum((c*d*gram(k,l) for k,c in x.items() for l,d in y.items()),Q(0))
def mass(x): return dot(x,x)

def split(x,q):
    row=[Q(0)]*q; child=[{} for _ in range(q)]
    for k,c in x.items():
        p=k[0]
        if len(k)==1:
            assert p<=q
            for j in range(p):
                row[j]+=c
                child[j]=add(child[j],{R(p):c/p})
        else:
            p,r=k;assert r<=q
            for j in range(r):
                l=Q(j<p)-Q(p,r)
                row[j]+=c*l
                child[j]=add(child[j],{R(r):c*l/r})
                if j<p: child[j]=add(child[j],{G(p,r):c/p})
    return row,child

def node_mass(row,child):return sum(c*c for c in row)+sum(mass(x) for x in child)
def subtract_parts(a,b):
    return [x-y for x,y in zip(a[0],b[0])],[add(x,y,Q(-1)) for x,y in zip(a[1],b[1])]

def word(row,ch,q,order=None):
    if order is None:order=range(q)
    before=node_mass(row,ch)
    a=Q(q-1,q**3)
    def gij(i,j):return Q(1) if i==j else Q(-1,q-1)
    inc=[dot({R(q):Q(1)},c) for c in ch]
    meanrow=sum(row)/q;meaninc=sum(inc)/q
    wp=[-row[i]+meanrow-(inc[i]-meaninc)/q for i in range(q)]
    zp=[-rho(q)/q*dot({G(q,q+1):Q(1)},c) for c in ch]
    u=[Q(0)]*q;z=[Q(0)]*q
    for i in order:
        du=4*zp[i]-8*a*wp[i]
        dz=-8*zp[i]-4*(1-4*a)*wp[i]
        u[i]+=du;z[i]+=dz
        for k in range(q):
            g=gij(i,k)
            wp[k]+=g*(du+a*dz)
            zp[k]+=a*(g*du+(dz if k==i else 0))
    meanu=sum(u)/q
    newrow=[row[j]-u[j]+meanu for j in range(q)]
    child=[add(add(ch[j],{R(q):(-u[j]+meanu)/q}),{G(q,q+1):-rho(q)/q*z[j]}) for j in range(q)]
    after=node_mass(newrow,child)
    assert before==after,(q,before,after)
    assert all(mass(c)>=0 for c in child)
    return newrow,child

def fnum(x):return float(x)
def report_value(x):return dict(exact=str(x),approx=float(x))
def same(a,b):return all(c==d for c,d in zip(a[0],b[0])) and all(clean(c)==clean(d) for c,d in zip(a[1],b[1]))

def direct_coeff(k,path):
    # Independent finite edge coefficient, summing the actual harmonic
    # profiles from all eligible earlier roots, without split recursion.
    p=k[0]
    if len(k)==1:
        return Q(1,p**(len(path)-1)) if all(j<p for j in path) else Q(0)
    p,r=k
    total=Q(0)
    for n in range(len(path)):
        if any(j>=p for j in path[:n]):break
        j=path[n]
        if j<r and all(t<r for t in path[n+1:]):
            total+=(Q(j<p)-Q(p,r))/(p**n*r**(len(path)-n-1))
    return total

def edge_checks():
    from itertools import product
    count=0
    for q in range(2,6):
        keys=[R(p) for p in range(2,q+1)]+[G(p,r) for p in range(2,q) for r in range(p+1,q+1)]
        splits={k:split({k:Q(1)},q) for k in keys}
        paths=[path for n in range(1,5) for path in product(range(q),repeat=n)]
        coords={}
        for k in keys:
            a,b=splits[k]
            vals=[]
            for path in paths:
                value=direct_coeff(k,path)
                expected=a[path[0]] if len(path)==1 else sum((c*direct_coeff(l,path[1:]) for l,c in b[path[0]].items()),Q(0))
                assert value==expected;count+=1
                vals.append(value)
            coords[k]=vals
        partial={}
        for k in keys:
            part=sum(v*v for v in coords[k])
            remainder=gram(k,k)-part
            assert remainder>=0;count+=1
            partial[k]=remainder
        for k in keys:
            for l in keys:
                overlap=sum(x*y for x,y in zip(coords[k],coords[l]))
                gap=gram(k,l)-overlap
                assert gap*gap<=partial[k]*partial[l];count+=1
    return count

def exact_local_tests():
    checks=0
    # Compare exact radial pairings with splitting identity, including cross pairing.
    for q in range(2,9):
        basis=[R(p) for p in range(2,q+1)]+[G(p,r) for p in range(2,q) for r in range(p+1,q+1)]
        splits={k:split({k:Q(1)},q) for k in basis}
        for k in basis:
            for l in basis:
                a,b=splits[k],splits[l]
                actual=sum(x*y for x,y in zip(a[0],b[0]))+sum(dot(x,y) for x,y in zip(a[1],b[1]))
                assert actual==gram(k,l), (q,k,l,actual,gram(k,l));checks+=1
        # Exact conservation across every local basis state, two schedules.
        for k in basis:
            for order in (list(range(q)),list(reversed(range(q)))):
                word(*splits[k],q,order);checks+=1
    # Feedback experiment: G(2,3), unnormalized squared norm 2.
    q=3;l=[Q(1,3),Q(1,3),Q(-2,3)]
    A=(l,[{R(3):v/3} for v in l])
    T=([Q(0)]*3,[{G(2,3):Q(1,2)},{G(2,3):Q(1,2)},{}])
    assert same((A[0],[add(x,y) for x,y in zip(A[1],T[1])]),split({G(2,3):Q(1)},3));checks+=1
    assert node_mass(*A)==node_mass(*T)==1;checks+=1
    A1=word(*A,q);T1=word(*T,q)
    assert same(T1,T);checks+=1
    for i in range(3):
        assert dot(A1[1][i],T1[1][i])==0;checks+=1
    # Signs of inherited tail differ; local q=3 root deposit and all immediate cone energies are identical.
    feedback={}
    for sgn in (1,-1):
        prep=(A[0],[add(x,y,Q(sgn)) for x,y in zip(A[1],T[1])])
        after=word(*prep,3)
        closed=(A1[0],[add(x,y,Q(sgn)) for x,y in zip(A1[1],T1[1])])
        assert same(after,closed);checks+=1
        assert node_mass(*after)==2;checks+=1
        t0=split(after[1][0],4)
        after0=word(*t0,4)
        feedback[str(sgn)]=dict(
            q3_root=report_value(sum(v*v for v in after[0])/2),
            q3_immediate_cones=[report_value(mass(c)/2) for c in after[1]],
            q4_child0_root_before=report_value(sum(v*v for v in t0[0])/2),
            q4_child0_root_after=report_value(sum(v*v for v in after0[0])/2),
            q4_child0_child_energies_after=[report_value(mass(c)/2) for c in after0[1]])
    assert feedback['1']['q3_immediate_cones']==feedback['-1']['q3_immediate_cones'];checks+=1
    assert feedback['1']['q4_child0_root_before']==feedback['-1']['q4_child0_root_before'];checks+=1
    raw=split(T1[1][0],4);late=word(*raw,4)
    diff=subtract_parts(late,raw)
    assert node_mass(*diff)>0;checks+=1
    active4=word(*split(A1[1][0],4),4)
    feedback['tail_activation_change_sq_unnormalized']=report_value(node_mass(*diff))
    feedback['q4_child0_root_cross_term_normalized']=report_value(sum(x*y for x,y in zip(active4[0],late[0])))
    # normalized plus input energy minus independent energy sum = <a,t>
    assert sum(x*y for x,y in zip(active4[0],late[0]))!=0;checks+=1
    return checks,feedback

def cascade(sign,stages):
    # q=2: (f0 +/- f1)/sqrt2 = 2(z0 +/- z1).
    root=[Q(0)]*2
    child=[{G(2,3):Q(-1,2)},{G(2,3):Q(-sign,2)}]
    assert node_mass(root,child)==1
    root,child=word(root,child,2)
    rootenergy=sum(v*v for v in root)
    firstcone=[mass(x) for x in child]
    deposited=rootenergy
    frontier={ (j,):x for j,x in enumerate(child) if x}
    data=[dict(stage=0,arity=2,frontier_nodes=len(frontier),deposited=report_value(deposited),unprocessed=report_value(sum(firstcone)),root_deposit=report_value(rootenergy),first_cones=[report_value(v) for v in firstcone])]
    protected=[Q(0),Q(0)]
    checks=1
    for depth in range(1,stages):
        q=2+depth
        out={};deposit=Q(0);per=[Q(0),Q(0)]
        for addr,x in frontier.items():
            inp=split(x,q)
            assert node_mass(*inp)==mass(x);checks+=1
            r,ch=word(*inp,q);checks+=1
            d=sum(v*v for v in r)
            deposit+=d;per[addr[0]]+=d
            for j,c in enumerate(ch):
                if c:out[addr+(j,)]=c
        deposited+=deposit
        frontier=out
        for i in (0,1):protected[i]+=per[i]
        rem=[sum((mass(x) for addr,x in frontier.items() if addr[0]==i),Q(0)) for i in (0,1)]
        for i in (0,1):assert protected[i]+rem[i]==firstcone[i];checks+=1
        assert deposited+sum(rem)==1;checks+=1
        data.append(dict(stage=depth,arity=q,frontier_nodes=len(frontier),deposited=report_value(deposited),unprocessed=report_value(sum(rem)),new_row_deposit=report_value(deposit),remaining_by_initial_cone=[report_value(v) for v in rem]))
    return checks,data

if __name__=='__main__':
    ne=edge_checks()
    n,feedback=exact_local_tests()
    n1,plus=cascade(1,5)
    n2,minus=cascade(-1,5)
    print(json.dumps(dict(python=platform.python_version(),exact_edge_profile_checks=ne,exact_local_checks=n,exact_cascade_checks=n1+n2,
       feedback=feedback,plus=plus,minus=minus,
       qualification='Exact rational radial/sector profile algebra on the full infinite cone, finite breadth-level schedule tests. Infinite limit is proved analytically, not inferred from tests. No Lean check or physical randomness.'),indent=2))
