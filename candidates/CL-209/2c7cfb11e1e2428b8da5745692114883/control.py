from fractions import Fraction as F
from bisect import bisect_right

base = 15625
c, s = 11753, 10296
x,y = 1,0
energies=[]
for j in range(88):
    energies.append(F(x*x,base**(2*j)))
    x,y=c*x+s*y,-s*x+c*y
assert len(set(energies))==88
path=list(range(0,88,2))+list(range(87,0,-2))
assert sorted(path)==list(range(88))

def out(i):
    return 125*(i+1)//88-125*i//88

def step(i):
    return path[(i+1)%88]-path[i]

table=sorted((energies[j],(step(i),out(i))) for i,j in enumerate(path))
threshold=[]
labels=[table[0][1]]
gaps=[]
for (a,sa),(b,sb) in zip(table,table[1:]):
    if sa!=sb:
        threshold.append((a+b)/2)
        labels.append(sb)
        gaps.append(b-a)
assert len(threshold)==77
assert min(gaps)>F(212428399,10**12)
assert 2*F(1,20000)+F(1,20000)**2<min(gaps)/2

def decode(j):
    return labels[bisect_right(threshold,energies[j])]

for r in range(88):
    i0=(69*r)%88
    j=path[i0]
    driver=data=0
    for i in range(88):
        d,k=decode(j)
        assert k==((i+1)*125+r)//88-(i*125+r)//88
        j+=d
        assert j==path[(i+i0+1)%88]
        assert abs(d)<=2
        driver+=abs(d)
        data+=k
    assert (j,driver,data)==(path[i0],174,125)
print("PASS 7744 exact transitions; 77 boundaries; 696 driver and 500 data reflections.")
