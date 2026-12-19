from fractions import Fraction as Q


def rotate(x,y,c,s):
    return c*x-s*y,s*x+c*y


for k in range(1,1025):
    u=Q(1,k)
    c=(1-u*u)/(1+u*u)
    s=2*u/(1+u*u)
    assert c*c+s*s==1
    x,y=rotate(Q(1),Q(0),c,s)
    a,b=rotate(x,-y,c,-s)
    err=(a-1)**2+b*b
    outbound=(c-1)**2+s*s
    assert err==4*s*s
    assert err/outbound==2*(1+c)
    assert err<=4*outbound
print("1024 exact rational rotation/reflection controls for the factor-two bound.")
