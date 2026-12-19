from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import gcd

checks = Counter()
def check(test, name):
    if not test:
        raise AssertionError(name)
    checks[name] += 1

def scan(r, weights):
    out = []
    for w in weights:
        t = r + w
        n = t.numerator // t.denominator
        out.append(n)
        r = t - n
    return tuple(out), r

def comps(n, k):
    if k == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for tail in comps(n - a, k - 1):
            yield (a,) + tail

cases = 0
for q in range(1, 9):
    for k in range(1, 6):
        for ms in comps(q, k):
            w = tuple(F(m, q) for m in ms)
            phases = [F(j, 2*q) for j in range(2*q)]
            for r in phases:
                c, end = scan(r, w)
                cases += 1
                check(sum(c) == 1 and c.count(1) == 1 and set(c) <= {0, 1}, 'one carry')
                check(end == r, 'residue return')
                s = r
                for i, wi in enumerate(w):
                    check(c[i] == ((s+wi)//1)-(s//1), 'cumulative floor formula')
                    check(wi != 0 or c[i] == 0, 'zero weight')
                    s += wi
                for j in range(k+1):
                    a, p = scan(r, w[:j]); b, v = scan(p, w[j:])
                    check(a+b == c and v == end, 'append')
                    g, z = scan(r, (sum(w[:j]), sum(w[j:])))
                    check(g == (sum(a),sum(b)) and z == end, 'grouping')
                    check(scan(p, w[j:]+w[:j]) == (b+a,p), 'cyclic covariance')
            for r in (F(0), F(1, 2*q)):
                for step in range(1, q+1):
                    if gcd(step,q) != 1:
                        continue
                    totals = [0]*k
                    for j in range(q):
                        p = (r+F(j*step,q)) % 1
                        c, end = scan(p,w)
                        check(end == p, 'phase step external')
                        totals = [a+b for a,b in zip(totals,c)]
                    check(tuple(totals) == ms, 'rational mesh counts')

# Positive and negative controls for exact threshold ties, order and repetition.
check(scan(F(1,2),(F(1,2),F(1,2))) == ((1,0),F(1,2)), 'shared threshold')
check(tuple((F(1,2)+F(1,2))//1 for _ in range(2)) == (1,1), 'parallel threshold')
check(scan(F(0),(F(1,3),)*3)[0] == (0,0,1), 'three-way shared')
check(tuple((F(0)+F(1,3))//1 for _ in range(3)) == (0,0,0), 'three-way parallel miss')
check(scan(F(1,2),(F(1,2),F(1,2)))[0] != tuple(reversed(scan(F(1,2),(F(1,2),F(1,2)))[0])), 'fixed-order symmetry breaking')
for j in range(100):
    check(scan(F(1,3),(F(3,5),F(2,5))) == ((0,1),F(1,3)), 'repeat same seed no frequency')
# A fixed one-unit sum of amplitudes/energies is not a one-unit support count.
for q in range(2,50):
    for j in range(1,q):
        a,b = F(j,q), 1-F(j,q)
        check(a+b == 1 and a>0 and b>0, 'divisible positive budget')
print('SCAN_CASES', cases)
print('CHECKS', dict(sorted(checks.items())))
print('TOTAL',sum(checks.values()))
print('PASS: exact finite/rational controls, not Lean or physical dynamics')
