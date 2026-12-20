from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from pathlib import Path
import functools
import importlib.util
import json
import platform

# Reuse the previously verified full radial-profile arithmetic as an independent
# test of the new abstract overlap formulas. The connector stages both in one dir.
p=Path(__file__).with_name('control-forward-cascade.py')
if not p.exists(): p=Path(__file__).parent.parent/'native-forward-cascade'/'control-forward-cascade.py'
spec=importlib.util.spec_from_file_location('radial',p)
radial=importlib.util.module_from_spec(spec);spec.loader.exec_module(radial)

counts=defaultdict(int)
def check(b,kind):
    assert b,kind
    counts[kind]+=1

def pref(a,b):return b[:len(a)]==a
def a_q(q):return Q(q-1,q**3)
def g(i,j,q):return Q(1) if i==j else -Q(1,q-1)
def w(v,i):return ('w',v,i)
def z(v):return ('z',v,0)
def add(x,k,c):
    x[k]=x.get(k,Q(0))+c
    if not x[k]:del x[k]
def plus(x,y,s=Q(1)):
    r=x.copy()
    for k,c in y.items():add(r,k,s*c)
    return r
@functools.lru_cache(None)
def pair(k,l,q):
    t,v,i=k;s,u,j=l;a=a_q(q)
    if t==s=='w':return g(i,j,q) if v==u else Q(0)
    if t==s=='z':return a/Q(q)**abs(len(v)-len(u)) if pref(v,u) or pref(u,v) else Q(0)
    if t=='z':return pair(l,k,q)
    if len(u)<=len(v) or not pref(v,u):return Q(0)
    return a*g(i,u[len(v)],q)/Q(q)**(len(u)-len(v)-1)
def dot(x,y,q):return sum((a*b*pair(k,l,q) for k,a in x.items() for l,b in y.items()),Q(0))
def step(x,v,i,q):
    a=a_q(q);wk=w(v,i);zk=z(v+(i,));wp=dot(x,{wk:1},q);zp=dot(x,{zk:1},q)
    y=x.copy();add(y,wk,4*zp-8*a*wp);add(y,zk,-8*zp-4*(1-4*a)*wp)
    check(dot(x,x,q)==dot(y,y,q),'native_unitarity');return y
def sweep(x,v,q):
    for i in range(q):x=step(x,v,i,q)
    return x

# Independently restrict actual w and z radial profiles to their common cone.
def parts(k,q):
    t,v,i=k;r=q+1
    if t=='z':return radial.split({radial.G(q,r):-radial.rho(q)/q},r)
    row=[-Q(j==i)+Q(1,q) if j<q else Q(0) for j in range(r)]
    return row,[{radial.R(q):c/q} if c else {} for c in row]
def restrict(k,path,q):
    _,parts0=parts(k,q)
    cur=parts0[path[0]]
    for j in path[1:]:cur=radial.split(cur,q+1)[1][j]
    return radial.split(cur,q+1)
def partpair(x,y):
    return sum(a*b for a,b in zip(x[0],y[0]))+sum(radial.dot(a,b) for a,b in zip(x[1],y[1]))
def directpair(k,l,q):
    v=k[1];u=l[1]
    if v==u:return partpair(parts(k,q),parts(l,q))
    if pref(v,u):return partpair(restrict(k,u[len(v):],q),parts(l,q))
    if pref(u,v):return directpair(l,k,q)
    return Q(0)

def gamma(v,u,q):return Q(1,q**abs(len(v)-len(u))) if pref(v,u) or pref(u,v) else Q(0)
def stiffness_col(v,q):
    # (I-a*S)(I-a*S*)/rho, a=1/sqrt(q).
    rho=Q(q-1,q);d={v:1/rho}
    for j in range(q):add(d,v+(j,),-1/(q*rho))
    if v:
        add(d,v[:-1],-1/(q*rho))
        for j in range(q):add(d,v[:-1]+(j,),1/(q*q*rho))
    return d

def stiffness(x,q):
    r={}
    for v,c in x.items():
        for u,d in stiffness_col(v,q).items():add(r,u,c*d)
    return r

def wave_checks():
    for q in range(2,7):
        nodes=[()] + [(i,) for i in range(q)] + [(i,j) for i in range(q) for j in range(q)] + [(i,i,j) for i in range(q) for j in range(q)]
        bank=[k for v in nodes for k in [z(v),w(v,0),w(v,q-1)]]
        for k in bank:
            for l in bank:
                check(pair(k,l,q)==directpair(k,l,q),'exact_radial_overlap')
        for u in nodes:
            for v in nodes:
                check(sum((gamma(u,t,q)*c for t,c in stiffness_col(v,q).items()),Q(0))==int(u==v),'infinite_gram_inverse_entries')
        # Distinct geometric contrast-star subspaces have zero cross Gram.
        tests=[(),(0,),(1,),(0,0),(0,1),(1,0),(0,0,0)]
        def grp(v):return [{w(v,i):1} for i in range(q-1)]+[{z(v+(i,)):1,z(v+(q-1,)):-1} for i in range(q-1)]
        for u in tests:
            for v in tests:
                if u==v:continue
                for c in grp(u):
                    for d in grp(v):check(dot(c,d,q)==0,'grouped_star_decoupling')
        # Powers of the exact sparse Q on the infinite tree, no boundary cutoff.
        # Descendant at m steps has unique path attaining maximum depth m.
        c={():Q(1)}
        for m in range(1,6):
            c=stiffness(c,q)
            check(max(map(len,c))<=m,'wave_power_radius')
            check(c.get((0,)*m)==(-Q(1,q-1))**m,'wave_leading_coefficients')
            check(all(value==(-Q(1,q-1))**m for v,value in c.items() if len(v)==m),'wave_leading_coefficients')
        check(stiffness_col((0,),q)[(1,)]==Q(1,q*(q-1)),'wave_leading_coefficients')

def target(x,q=2):
    # All states here have only root-level active w/z outside the source cone.
    a=a_q(q);t=1
    B=sum((c*g(i,t,q) for (tag,v,i),c in x.items() if tag=='w' and v==()),Q(0))
    C=dot(x,{z((t,)):1},q)
    return C*C/a+(q-1)*a*B*B

def rec(v):return {'exact':str(v),'approx':float(v)}
def returns():
    # The source branch is label 0. No inverse factors, deletion, or reset.
    q=2;a=a_q(q);results=[]
    for L in range(1,17):
        b=(0,)*L;x={z(b+(0,)):Q(1),z(b+(1,)):-Q(1)}
        n=dot(x,x,q);check(n==Q(1,4),'return_exact')
        check(sweep(x,(),q)==x,'return_exact')
        y=sweep(x,b,q)
        check(dot(y,{z(b):1},q)/a==Q(3,16),'return_exact')
        # Direct pair: local source word and one remote ancestor word.
        xx=sweep(y,(),q);direct=target(xx)/n
        check(direct==Q(3501,262144)*Q(1,4)**(L-1),'return_exact')
        # All intermediate ancestor responses actually execute in turn.
        for j in range(L-1,-1,-1):
            v=(0,)*j;effect=dot(y,{z(v+(0,)):1},q)/a
            check(effect==Q(3,16)*Q(13,32)**(L-1-j),'return_exact')
            # Exact equivalence of the local increment (not the whole state).
            local={z(v+(0,)):effect}
            diff=plus(sweep(local,v,q),local,Q(-1))
            after=sweep(y,v,q)
            check(plus(after,y,Q(-1))==diff,'return_exact')
            y=after
        chain=target(y)/n
        check(chain==Q(3501,262144)*Q(169,1024)**(L-1),'return_exact')
        # Equal initial cone energies, unlike phases with respect to a reference.
        p={};neg={}
        for sign in (-1,1):
            inp=plus(x,{z((1,)):1},Q(sign));nn=dot(inp,inp,q)
            check(nn==Q(3,8),'return_exact')
            neg[sign]=target(sweep(inp,(),q))/nn
            out=sweep(inp,b,q)
            for j in range(L-1,-1,-1):out=sweep(out,(0,)*j,q)
            p[sign]=target(out)/nn
        check(neg[-1]==neg[1],'return_exact')
        check(p[1]-p[-1]==Q(191,2048)*Q(13,32)**(L-1),'return_exact')
        results.append({'depth':L,'direct':rec(direct),'neighbor_return':rec(chain),'phase_minus':rec(p[-1]),'phase_plus':rec(p[1]),'phase_difference':rec(p[1]-p[-1])})
    return results

def inverse_step(x,v,i,q):
    a=a_q(q);wk=w(v,i);zk=z(v+(i,));wp=dot(x,{wk:1},q);zp=dot(x,{zk:1},q)
    y=x.copy();add(y,wk,-8*a*wp-4*(1-4*a)*zp);add(y,zk,-8*zp+4*wp)
    check(dot(x,x,q)==dot(y,y,q),'native_inverse');return y

def skew(x,v,q=2):
    y=x
    for i in reversed(range(q)):y=inverse_step(y,v,i,q)
    # The inverse word uses the same full actual sector factors.
    check(sweep(y,v,q)==x,'native_inverse')
    return {k:c/2 for k,c in plus(sweep(x,v,q),y,Q(-1)).items()}

def autonomous_checks():
    q=2;a=a_q(q);out=[]
    kz0=skew({z((0,)):1},(),q)
    check(target(kz0)==Q(325,8192),'autonomous_tail_coefficients')
    for L in range(1,7):
        b=(0,)*L;d={z(b+(0,)):Q(2),z(b+(1,)):-Q(2)}
        # Test all strict ancestors and off-path siblings, both first two
        # descendant levels and extra deeper descendants. The full infinite
        # cancellation is established by the pairwise mean argument in the proof.
        centers={(),b,(1,),(1,0),(1,1)}
        for i in range(L):centers.update({(0,)*i,(0,)*i+(1,)})
        for m in range(1,4):centers.update(b+p for p in product(range(2),repeat=m))
        kb=skew(d,b,q)
        lam=Q(15,16)*Q(1,2)**(L-1)
        for v in centers:
            kv=skew(d,v,q)
            for k in (w((),0),z((0,)),z((1,))):
                check(dot(kv,{k:1},q)==(dot(kb,{k:1},q) if v==b else 0),'global_skew_cancellation')
        for k in (w((),0),z((0,)),z((1,))):
            check(dot(kb,{k:1},q)==dot({z((0,)):lam},{k:1},q),'autonomous_tail_coefficients')
        c=lam*lam*target(kz0)/4
        check(c==Q(73125,8388608)*Q(1,4)**(L-1),'autonomous_tail_coefficients')
        out.append({'depth':L,'initial_ancestor_read_slope':rec(lam*a),'target_energy_t4_coefficient':rec(c)})
    return out

if __name__=='__main__':
    wave_checks();r=returns();a=autonomous_checks()
    print(json.dumps({'python':platform.python_version(),'exact_checks':dict(counts),'total_exact_checks':sum(counts.values()),'native_returns':r,'autonomous_skew_comparison':a,'qualification':'Fixed finite width on an infinite selected cone. Full radial pairings, exact sparse entries of the infinite inverse, exact native unitary words. Conditional comparison wave equation only; no physical clock, new Lean checks, or exclusive record.'},indent=2))
