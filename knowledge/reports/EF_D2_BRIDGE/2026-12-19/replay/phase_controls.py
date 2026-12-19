from fractions import Fraction as Q

def control(p, sigma):
    k = p**3
    d = (p-1)*(k-p+1)
    c = Q(2*(p-1)-k,k)
    s = Q(2*sigma,k)
    x,y = Q(1),Q(0)
    total = Q(0)
    weighted, variation, prior = Q(0), Q(0), None
    mass = lambda n: Q((3*n+1)%7,5)
    for n in range(129):
        assert x*x+d*y*y == 1
        X = x*x-d*y*y
        Y = 2*x*y
        boundary = c*X+s*d*Y
        assert 2*s*d*total == c-boundary
        if prior is not None:
            variation += (mass(n)-prior)*boundary
        assert 2*s*d*weighted == mass(0)*c - mass(n)*boundary + variation
        weighted += mass(n)*Y
        prior = mass(n)
        total += Y
        x,y = c*x-s*d*y,s*x+c*y
    a = 1-8*Q(p-1,k)*(1-Q(p-1,k))
    B = 1-a*a
    gap = (a*a-B)**2-a**4
    assert gap == B*(1-3*a*a)
    assert (gap>0) if p<4 else (gap<0)
    return gap

for p in range(2,25):
    for sigma in (-1,1):
        gap = control(p,sigma)
        if p in (2,3,4) and sigma==1:
            print(f"P={p}: exact final-only minus repeated normalized read energy = {gap}")
print("PASS: 5934 exact finite phase states; 46 exact schedule controls")
