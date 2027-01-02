from fractions import Fraction as Q
from itertools import product
def rot(k,x,y):
    k=Q(k)
    return ((1-k*k)*x-2*k*y)/(1+k*k),(2*k*x+(1-k*k)*y)/(1+k*k)
def move(row,k,a,b,undo=False):
    x,y,*rails=row
    f,g=rails[:8],rails[8:]
    if undo:
        x,f[0]=rot(-a,x,f[0])
        y,g[0]=rot(-b,y,g[0])
        x,y=rot(-k,x,y)
        return [x,y]+f[1:]+f[:1]+g[1:]+g[:1]
    x,y=rot(k,x,y)
    x,f[-1]=rot(a,x,f[-1])
    y,g[-1]=rot(b,y,g[-1])
    return [x,y]+f[-1:]+f[:-1]+g[-1:]+g[:-1]
def write(rows):
    for i,j in [(2,1),(10,2)]:
        for r in range(4):
            if not r&j:
                rows[r][i],rows[r+j][i]=rows[r+j][i],rows[r][i]
    return rows
def step(rows,c):
    return write([move(r,*c) for r in rows])
def undo(rows,c):
    return [move(r,*c,undo=True) for r in write([r[:] for r in rows])]
def norm(x):return sum(u*u for u in x)
def init(x):return [x]+[[0]*18 for _ in range(3)]
choices=[0,1,-1,2,-2,Q(1,2)]
count=0
for c in product(choices,repeat=3):
    allrows=[[Q((i+7*j)%13-6,9) for i in range(18)] for j in range(4)]
    assert undo(step(allrows,c),c)==step(undo(allrows,c),c)==allrows
    for x in [[1,0]+[0]*16,allrows[0]]:
        w=init(x)
        t=[0,0]
        for n in range(6):
            w=step(w,c)
            x=move(x,*c)
            assert not any(w[3]) and list(map(sum,zip(*w)))==x
            assert sum(map(norm,w))==norm(x)
            for i,j in enumerate([2,10]):
                t[i]+=x[j]**2
                assert w[i+1][j]==x[j] and norm(w[i+1])==t[i]
            count+=1
w=init([1,0]+[0]*16)
for _ in range(2):w=step(w,(1,1,2))
assert list(map(norm,w))==[0,Q(9,25),Q(16,25),0]
w=init([1,0]+[0]*16)
for _ in range(9):w=step(w,(0,1,1) if _==0 else (1,0,0))
assert not any(w[1]) and w[0][2]==1
print(count,'finite pre-return steps, 216 arbitrary inverses and delayed weights passed')
