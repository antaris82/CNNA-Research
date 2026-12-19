from fractions import Fraction as F

l=F(4,125)
g=(1-l)*l
c=1-8*g
assert c==F(11753,15625)
s=F(-10296,15625)
assert c*c+s*s==1
w=(F(1),F(0))
v=(c,s)
u=(c*c-s*s,2*c*s)
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))
def dist(a,b):
    return sum((i-j)**2 for i,j in zip(a,b))
assert dot(w,v)==c
assert dot(u,w)==2*c*c-1<c
assert dist(u,w)>dist(w,v)
route=list(range(0,88,2))+list(range(87,0,-2))
assert route[route.index(0)+1]==2 and route[(route.index(1)+1)%88]==0
print(f'PASS exact pair change {dot(w,v)} -> {dot(u,w)}; squared-distance increase {dist(u,w)-dist(w,v)}.')
