"""Finite contact stability radius for q*, including the startup interval.
Use complex powers with denominator 8^k. All intervals are rounded outwards.
"""
from math import isqrt

def margins(n,bits):
    d=1<<bits
    h=isqrt(7*d*d)
    c,s,m=1,0,1
    lows=[0,0]
    highs=[0,0]
    lower,upper=d,d
    for k in range(n):
        for i in (0,1):
            t=(2*i-1)*s
            x,y=sorted((t*h,t*(h+1)))
            for f in (81,256):
                lows[i]+=(m*d+x)*f//(674*m)
                highs[i]+=-((-(m*d+y)*f)//(674*m))
                if lows[i]//d!=highs[i]//d:
                    raise ArithmeticError('threshold unresolved')
                r=lows[i]%d
                q=highs[i]%d
                if min(r,d-q)<lower:
                    lower=min(r,d-q)
                upper=min(upper,q,d-r)
        c,s,m=c-21*s,3*c+s,8*m
    if not 0<lower<=upper:
        raise ArithmeticError('nonpositive margin')
    u=0
    while lower*(1<<u)<2*d:
        u+=1
    # κ=2. The extra step covers final transfer.
    return (lower*10**12//d,-(-upper*10**12//d),lower*10**12//(8*d),1+u)

if __name__=='__main__':
    print('N margin_low margin_high tolerance sufficient_gap; scale 10^12')
    for n in (4,64,256,2049,6000):
        x=margins(n,96)
        if x!=margins(n,192): raise ArithmeticError((n,x))
        print(n,*x)

def robust(n=6000):
    # For any cumulative deviation <= epsilon in units of 10^-12,
    # verify the inequalities of section 8.18 at g=kappa=2.
    margin=margins(n,96)[0]
    scale=10**12
    epsilon=500000
    if not margin>8*epsilon:
        raise ArithmeticError('insufficient stability margin')
    v=margin-epsilon
    z=min(scale,2*v)
    x=z*(2*scale-z)//scale
    lower=[x]
    for _ in range(7):
        a=max(0,scale-2*x)
        x=scale+(-(scale-x)*a*a//(scale*scale))
        lower.append(x)
    if 2*lower[6]<=scale or lower[7]!=scale:
        raise ArithmeticError('completion not certified')
    print(n,'uniform cumulative error',epsilon,'lower bound on excess',v)
    print('g=kappa=2, lower bounds from contact through gap 7, scale',scale)
    print(*lower)

if __name__=='__main__':
    robust()
