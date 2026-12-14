from fractions import Fraction as F

pairs = [
    ((1,-1,-1,-1,1,1,-1,1,1), (1,-1,-1,1,-1,-1,-1,1,1)),
    ((1,-1,-1,-1,1,1,1,-1,1,1,-1,1), (1,-1,-1,1,1,-1,-1,-1,-1,1,-1,1)),
]

def corr(x):
    return tuple(sum(a*b for a,b in zip(x,x[k:])) for k in range(len(x)))

def fourth(x):
    c,d,t = F(-3,4),F(7,32),F(0)
    for a in x[:3]:
        t = -2*a+c*t
    return c*x[3]+d*t

for x,y in pairs:
    assert tuple(a*a for a in x)==tuple(b*b for b in y)
    assert corr(x)==corr(y)
    assert all(y!=tuple(e*a for a in z) for e in (1,-1) for z in (x,x[::-1]))
    cyclic = [(z==x,e,k) for z in (x,x[::-1]) for e in (1,-1) for k in range(len(x))
              if y==tuple(e*a for a in z[k:]+z[:k])]
    if len(x)==9:
        assert (True,-1,3) in cyclic
    else:
        assert not cyclic
    ax,ay = fourth(x),fourth(y)
    assert (ax,ay,ay*ay-ax*ax)==(F(157,256),F(-227,256),F(105,256))
    print(len(x), "lag table", corr(x))
    print("  signed/reversed cyclic matches:",cyclic)
    print("  fourth amplitudes:",str(ax),str(ay),"squared-energy gap:",ay*ay-ax*ax)
