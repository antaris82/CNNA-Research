from fractions import Fraction as Q
from itertools import product, permutations
from collections import Counter


def require(p, tag):
    if not p:
        raise AssertionError(tag)
    counts[tag] += 1


counts = Counter()


def bisection(f, steps):
    a, b = Q(0), Q(1)
    require(f(a) != f(b), 'endpoint labels')
    for n in range(steps):
        c = (a + b) / 2
        if f(c) == f(a):
            a = c
        else:
            b = c
        require(f(a) != f(b), 'bisection flip')
        require(b - a == Q(1, 2 ** (n+1)), 'bisection width')
    return a, b


for cut in (Q(1, 3), Q(1, 2), Q(2, 3), Q(4, 9), Q(8, 11)):
    for inclusive in (False, True):
        f = lambda q: q >= cut if inclusive else q > cut
        a, b = bisection(f, 80)
        require(a <= cut <= b, 'known boundary trapped')

# A discontinuous rational label not a simple monotone threshold.
a, b = bisection(lambda q: bool(q.numerator % 2), 80)
require(a == 0, 'nonmonotone boundary at zero')

# Existing native circle parametrization, DRP register formula, constant initial ledger.
for m in (8, 16, 32, 64, 128, 256):
    xs = [Q(i,m) for i in range(m+1)]
    def amp(t):
        return (1-t*t)/(1+t*t), (2*t)/(1+t*t)
    for t in xs:
        a, b = amp(t)
        require(a*a+b*b == 1, 'circle normalization')
        require((a != 0 and b != 0) == (0 < t < 1), 'interior coexistence')
        for g in (Q(0),Q(1),Q(3,7),Q(288,625)):
            l, r = g*a*a, g*b*b
            require(l+r == g, 'constant calibrated budget')
            require((l != 0 and r != 0) == (g != 0 and 0 < t < 1), 'actual formula support')
    for s,t in zip(xs,xs[1:]):
        a,b = amp(s); c,d = amp(t)
        chord = (a-c)**2+(b-d)**2
        require(chord == 4*(s-t)**2/((1+s*s)*(1+t*t)), 'exact chord')
        require(chord <= 4*(s-t)**2, 'chord modulus')
        require(abs(a*a-c*c) <= 4*abs(s-t), 'energy modulus')

# Residual signatures on all words <=4. Completed pair languages contain exactly
# two words, so suffixes of length >2 can never witness a distinction.
alphabet = range(4)
words = [w for n in range(5) for w in product(alphabet,repeat=n)]
suffixes = [w for w in words if len(w)<=2]
languages = ({(0,1),(1,0)}, {(2,3),(3,2)})
def sig(w):
    return tuple(tuple(v for v in suffixes if w+v in L) for L in languages)
def now(w):
    return tuple(w in L for L in languages)
classes = {}
for w in words:
    classes.setdefault(sig(w),[]).append(w)
for group in classes.values():
    for w in group:
        require(now(w) == now(group[0]), 'residual current read')
        for o in alphabet:
            require(sig(w+(o,)) == sig(group[0]+(o,)), 'residual extension')
require(now(()) == now((0,)) and sig(()) != sig((0,)), 'snapshot collision')
require(now((0,1)) == (True,False) and now((0,0)) == (False,False), 'multiplicity control')

# Positive and negative controls for a reversible two-lane translation on Z.
# This is a set-theoretic toy with a pre-existing budget, not native DRP dynamics.
def step(x): return x[0]+1,x[1]
def back(x): return x[0]-1,x[1]
def read(x): return x[1] if x[0]>=0 else (False,False)
for n in range(-100,101):
    for b in product((False,True),repeat=2):
        x=n,b
        require(back(step(x)) == x and step(back(x)) == x, 'reversible shift')
        require(step(x)[1] == b, 'occupancy invariant')
for b in product((False,True),repeat=2):
    x=-1,b
    require(read(x) == (False,False), 'dark initial read')
    for n in range(101):
        x=step(x)
        require(read(x) == b, 'persistent occupancy')
        require(sum(read(x)) == sum(b), 'budget not generated')
require(read(step((-1,(True,False)))) != read(step((-1,(False,True)))), 'same trigger different output')
# Linear extension to rational amplitudes: a common shift preserves both supports.
for a,b in product([Q(-1),Q(0),Q(1),Q(3,5),Q(4,5)],repeat=2):
    x={(-1,0):a,(-1,1):b}
    for n in range(1,10):
        x={(p+1,i):v for (p,i),v in x.items()}
        energy=[sum(v*v for (p,i),v in x.items() if p>=0 and i==j) for j in (0,1)]
        require(energy == [a*a,b*b], 'linear shift mixed-support control')

print('CONTROL_COUNTS', dict(sorted(counts.items())))
print('TOTAL',sum(counts.values()))
print('RESIDUAL_CLASSES',len(classes),'WORDS',len(words))
print('PASS: exact finite/rational tests; no Lean execution or physical model validation')
