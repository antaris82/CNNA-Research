from fractions import Fraction as F

c, d, w = F(-3,4), F(7,32), F(7,64)

def norm(x):
    return sum(t*t for t in x)

def k(x):
    z = [0,0] + x + [0,0]
    return [b-a for a,b in zip(z,z[2:])]

def cycle(a,b):
    y,v = c*a+d*b,c*b-2*a
    z,r = d*v,c*v
    assert y*y+z*z+w*r*r == a*a+w*b*b
    return y,z,r

def delta(a,y):
    return (1+c*c)*y-2*c*a

count = 0
for m in range(1,33):
    for j in range(-6,7):
        a = F(j,3)
        x = [v for i in range(m) for v in (a*(-1)**i,0)]
        shifted = [0]+x
        assert norm(x)==norm(shifted)==m*a*a
        assert norm(k(x))==norm(k(shifted))==(4*m-2)*a*a
        b,steady = 0,-F(24,25)*a
        for i in range(m):
            t = x[2*i]
            assert shifted[2*i]==0
            assert shifted[2*i+1]==t and shifted[2*i+2]==0
            assert cycle(shifted[2*i],0)==(0,0,0)
            y,_,b = cycle(t,b)
            assert delta(t,y)==(c*c)**i*delta(a,c*a)
            y,_,steady = cycle(t,steady)
            assert 25*y==-24*t and steady==F(24,25)*t
            count += 1
y,z,b = cycle(1,0)
assert b==F(3,2)
assert cycle(1,b)[0]==-F(27,64)
y,z,r = cycle(-1,b)
assert y==F(69,64)
assert [65536*q for q in (y*y,z*z,w*r*r,1,w*b*b)]==[76176,2401,3087,65536,16128]
print(count,"sample pairs passed")
