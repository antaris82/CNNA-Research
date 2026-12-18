from fractions import Fraction as Q
import json
assert __debug__
d=Q(1,18)
def ordered(a,b):
    # input coordinates a,b in the sibling and opposite directions
    u,v=Q(2,3)*a-d*b,Q(b)
    return u,v, v+d*u,Q(2,3)*a
n=choices=0
for a in range(-100,101):
    for b in range(-100,101):
        u,v,B,A=ordered(a,b)
        assert A==u+d*v
        assert B*B+A*A==(1-d)**2*(u*u+v*v)+2*d*(u+v)**2
        assert (A==B==0)==(a==b==0)
        q=max(A*A,B*B)
        r=min(u*u,v*v)
        x,y=max(abs(u),abs(v)),min(abs(u),abs(v))
        assert (q<r)==(u*v<0 and 18*x<19*y)
        if u*v<0: assert q==(x-d*y)**2
        if q<r: choices+=1
        n+=1
def test(a,b):
    u,v,B,A=ordered(Q(a),Q(b))
    q=max(A*A,B*B)
    r=min(u*u,v*v)
    return [str(x) for x in [a,b,u,v,B,A,q,r]]+[q<r]
examples=[test(*p) for p in [(17,-12),(19,12),(37,-24),(323,-12),(0,0),(Q(33,2),-12),(Q(35,2),-12)]]
# Exact boundary with u/v = -19/18 and reversed roles.
edge1=test(27,-18)
edge2=test(Q(305,12),-19)
assert edge1[6]==edge1[7] and edge2[6]==edge2[7]
print(json.dumps(dict(samples=n,feasible=choices,columns='a b u v B_after_A A_after_B max_after_squared min_before_squared feasible'.split(),examples=examples,boundaries=[edge1,edge2]),indent=2))
