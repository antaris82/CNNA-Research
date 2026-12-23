"""Small rational controls for H6. See ChannelWindows and ChannelIdentity for proofs."""
from fractions import Fraction as Q
from itertools import product
from math import floor

def require(test):
    if not test: raise ArithmeticError("control failed")

def step(r,w):
    require(len(r)==len(w) and sum(w)==1)
    x=[a+b for a,b in zip(r,w)]
    marks=[floor(z) for z in x]
    return [z-m for z,m in zip(x,marks)],marks

def run():
    N=12
    grid=[Q(i,N) for i in range(N)]
    for a,b in product(grid,repeat=2):
        u=(1-a+b)/2
        _,m=step((a,b),(u,1-u))
        require(m[0]==m[1])
    print("forced equal decisions",N*N)
    for r in [(0,0),(Q(1,4),Q(3,4))]:
        for choices in product((0,Q(1,2),1),repeat=7):
            x=r
            sequence=[]
            for a in choices:
                x,m=step(x,(a,1-a))
                sequence.append(sum(m))
            if r==(0,0) and Q(1,2) in choices:
                require(sequence[choices.index(Q(1,2))]==0)
            else:
                require(set(sequence)=={1})
    print("three-setting sequences, two initial conditions",2*3**7)
    for n in range(1,14):
        for p in grid:
            w=p
            for k in range(39):
                w+=Q((3*k+8)%13,12)
                require(sum(floor((w+j)/n) for j in range(n))==floor(w))
    print("equal subdivisions",13*N*39)
    tested=0
    inputs=[(Q(a,6),Q(b,6),Q(6-a-b,6)) for a in range(7) for b in range(7-a)]
    for r in product(grid[::2],repeat=3):
        x=r
        E=P=D=0
        for w in inputs:
            x,m=step(x,w)
            a,b,c=m
            E+=sum(m)!=1
            P+=a*b+a*c+b*c
            D+=sum(m)==2
            require(E+sum(r)==P+D+sum(x))
            tested+=1
    print("three-channel window identities",tested)

if __name__=="__main__":run()
