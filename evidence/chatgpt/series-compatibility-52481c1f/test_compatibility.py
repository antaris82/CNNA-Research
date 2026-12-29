"""Small independent checks on the analytical steps in the compatibility review."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import math

if not __debug__:
    raise SystemExit('Run without -O.')

def mul(a,b):
    return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in zip(*b)) for row in a)
def diff(a,b):
    return tuple(tuple(x-y for x,y in zip(r,s)) for r,s in zip(a,b))
def pair(a,b):
    return ((a[0],a[1]),(b[0],b[1]))
def transpose(a):
    return tuple(zip(*a))
p=((1,0),(0,0))
q=((0,0),(0,1))
I=((1,0),(0,1))

def cut(a):
    return mul(p,mul(a,p))

up=((0,1),(0,0))
down=transpose(up)
assert cut(mul(up,down))==p
assert mul(cut(up),cut(down))==((0,0),(0,0))
mats=[pair(z[:2],z[2:]) for z in product((-1,0,1),repeat=4)]
count=0
for a,b in product(mats,repeat=2):
    loss=diff(cut(mul(a,b)),mul(cut(a),cut(b)))
    assert loss==cut(mul(a,mul(q,b)))
    count+=loss[0][0]!=0
assert count==2916
print('Compression: 6561 matrix pairs, 2916 nonzero defects. Root read 1 versus 0.')

# A closed observation on the full direct sum requires the omitted-to-observed block to vanish.
for a in mats:
    fibers=all(mul(a,((x,),(y,)))[0]==mul(a,((x,),(0,)))[0] for x,y in product((-1,0,1),repeat=2))
    assert fibers==(a[0][1]==0)
    assert mul(a,a)[0][0]==a[0][0]**2+a[0][1]*a[1][0]
    if fibers:
        z=I
        for n in range(7):
            assert z[0]==(a[0][0]**n,0)
            z=mul(z,a)
assert mul(up,up)[0][0]==up[0][0]**2 and up[0][1]!=0
print('Block return and closure: 81 two-dimensional maps, including zero return with nonzero input block.')

# Rational chart for the binary-ternary rotation. The second coordinate has squared weight 7/16.
c=Q(-3,4)
s2=1-c*c
R=((c,-s2),(1,c))
W=((1,0),(0,s2))
assert mul(transpose(R),mul(W,R))==W
assert mul(R,R)[0][0]==Q(1,8)
assert mul(cut(R),cut(R))[0][0]==Q(9,16)
assert cut(mul(R,mul(q,R)))[0][0]==Q(-7,16)
z=I; reads=[]
for j in range(20):
    reads.append(z[0][0])
    z=mul(R,z)
assert all(reads[i+2]==2*c*reads[i+1]-reads[i] for i in range(18))
print('Return on the active plane: 1/8 versus 9/16, omitted term -7/16, 18 two-read identities.')

# Fixed-width word tree, one parent and its first child.
for k in range(1,10):
    size=2*k+1
    def star(center,children):
        m=[[0]*size for _ in range(size)]
        for t in children:
            m[center][center]+=1
            m[t][t]+=1
            m[center][t]=m[t][center]=-1
        return m
    lhs=star(0,range(1,k+1))
    rhs=star(1,range(k+1,2*k+1))
    assert diff(mul(lhs,rhs),mul(rhs,lhs))[0][k+1]==1
print('Nine adjacent-star pairs: parent–grandchild commutator entry 1.')
# Two one-edge blocks, unresolved interface. Elimination of the interface after addition gives series conductance 1/2.
for u,v in product(range(-4,5),repeat=2):
    m=Q(u+v,2)
    assert (u-m)**2+(v-m)**2==Q((u-v)**2,2)
    if u!=v:assert (u-u)**2+(v-v)**2 < Q((u-v)**2,2)
print('Static gluing: 81 terminal pairs, with a single shared voltage.')
# Cofinite prescription compared with the free solution on the same marked children.
count=0
for k in range(1,5):
    for a in product(range(-2,3),repeat=k):
        mu=Q(sum(a),k)
        free=sum((mu-x)**2 for x in a)
        for m in range(-2,3):
            assert sum((m-x)**2 for x in a)-free==k*(m-mu)**2
            count+=1
assert count==3900
print('Star energies: 3900 cases including equality at the mean and the single-child case.')

# A finite orientation check for the lower bound. The proof of strong approximation is a Hilbert-space argument.
J=((0,-1),(1,0))
assert mul(J,J)==((-1,0),(0,-1))
for k in range(-50,51):
    s=Q(k,7)
    assert (s-J[0][0])**2+J[1][0]**2==s*s+1
assert mul(transpose(J),J)==I
print('Eigenline calculation: 101 scalar tests. No finite computation establishes the infinite-dimensional closure.')
