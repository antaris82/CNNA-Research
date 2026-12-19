from fractions import Fraction as Q
from random import Random


def project(side, l, g, x, y):
    if side == 0:
        return x, Q(0)
    return l*x-g*y, -x+(1-l)*y


def reflect(z, i, side, l, g):
    x,y = z[i]
    p,q = project(side,l,g,x,y)
    out = [(-a,-b) for a,b in z]
    out[i] = 2*p-x, 2*q-y
    return out


def block(z,i,l,g):
    for side in (1,0,1,0):
        z=reflect(z,i,side,l,g)
    return z


def energy(z,gs):
    return sum(a*a+g*b*b for (a,b),g in zip(z,gs))


rng = Random(209)
checks = 0
for size in range(1,9):
    for _ in range(32):
        widths = [rng.randrange(2,30) for _ in range(size)]
        ls = [Q(w-1,w**3) for w in widths]
        gs = [l*(1-l) for l in ls]
        z0 = [(Q(rng.randrange(-7,8),3),Q(rng.randrange(-7,8),5)) for _ in widths]
        order = list(range(size))
        rng.shuffle(order)
        local, run = z0, z0
        for n in range(6):
            assert local == run and energy(run,gs) == energy(z0,gs)
            assert all(block(run,i,ls[i],gs[i])[j] == run[j]
                       for i in order for j in order if j != i)
            checks += 1
            local = [block([x],0,l,g)[0] for x,l,g in zip(local,ls,gs)]
            for i in order:
                run=block(run,i,ls[i],gs[i])
        test = [((a+1)*Q(1,7),b*Q(-1,4)) for a,b in run]
        err = [(a-c,b-d) for (a,b),(c,d) in zip(run,test)]
        assert energy(err,gs) == sum(energy([x],[g]) for x,g in zip(err,gs))
l=Q(1,8)
g=l*(1-l)
x=[(Q(1),Q(0))]
assert block(block(x,0,l,g),0,l,g) != block(x,0,l,g)
print(f"Exact rational parallel words, repeated counts, and energy: {checks} stages.")
print("Overlap control: issuing the same lane twice is not the independent-lane theorem.")
