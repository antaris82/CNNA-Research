from fractions import Fraction as F
from math import isqrt
import random

def d2(p):
    l = F(p-1,p**3)
    return 16*l*(1-l)

def m(t,c):
    v=t*t/c
    return isqrt(v.numerator//v.denominator)

rng=random.Random(209)
part=positive=0
for p in range(2,31):
    c=d2(p)
    for _ in range(120):
        T=F(rng.randrange(200),173)
        xs=[F(rng.randrange(700),137) for _ in range(rng.randrange(15))]
        current=T
        increments=[]
        for x in xs:
            after=current+x
            delta=m(after,c)-m(current,c)
            assert delta in (m(x,c),m(x,c)+1)
            increments.append(delta)
            current=after
        assert sum(increments)==m(T+sum(xs),c)-m(T,c)
        part+=1
    grid=[F(i,401) for i in range(1,402) if m(F(i,401),c)==0][:40]
    for i,t in enumerate(grid):
        for v in grid[i+1:]:
            low,high=0,2*1604
            while high-low>1:
                mid=(low+high)//2
                if m(v+F(mid,1604),c)==0:
                    low=mid
                else:
                    high=mid
            u=F(high,1604)
            assert m(v+u,c)-m(v,c)==1 and m(t+u,c)-m(t,c)==0
            positive+=1
print(f'PASS {part} cumulative partitions and {positive} distinct pairs separated by a common rational suffix.')
