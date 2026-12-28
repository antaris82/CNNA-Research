from fractions import Fraction as F
from math import ceil
nchecks = 0
max_n = 0
for p in range(3, 151):
    g = F(1,p*p)
    a = 1 - 8*g*(1-g)
    d = 1 - a*a
    assert a == 2*(2*g-1)**2-1 and 0 <= a < 1 and 0 < d <= 16*g
    nchecks += 3
    fuel = ceil(1/(1-a))
    x,y = F(1),F(0)
    n = 0
    while True:
        nx,ny = a*x-d*y, x+a*y
        assert x >= 0 and y >= 0 and x*x+d*y*y == 1
        assert nx+(1-a) <= x and ny >= 0
        nchecks += 5
        if nx <= 0:
            assert n <= fuel and nx*nx <= d and nx*nx+d*ny*ny == 1
            assert d*ny*ny >= (1-d)**2 and 2*d <= 32*g
            nchecks += 5
            break
        x,y = nx,ny
        n += 1
        assert n <= fuel
    max_n = max(max_n,n+1)
print(f'148 exact rational adjacent arities; {nchecks} assertions; largest even-turn block count {max_n}; PASS')

# Compare the actual mode matrix algebra before any ambient Omega binding.
mode_checks = 0
for p in range(3,151):
    u = F(1,p*p); c = 2*u-1; coeff = 4*c
    a = 2*c*c-1; d = 1-a*a
    def mode(z):
        x,y = z; return ((4*u-1)*x+2*u*y, -2*x-y)
    def embed(z):
        x,y = z; return (x+u*coeff*y,-coeff*y)
    assert coeff*coeff*u*(1-u) == d
    mode_checks += 1
    for i in range(-3,4):
        for j in range(-3,4):
            x,y = F(i,3),F(j,5)
            assert mode(mode(embed((x,y)))) == embed((a*x-d*y,x+a*y))
            mode_checks += 1
print(f'{mode_checks} exact rational coordinate identities; PASS')
