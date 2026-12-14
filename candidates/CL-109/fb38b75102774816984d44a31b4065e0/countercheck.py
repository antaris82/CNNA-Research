"""CL-109 independent countercheck (exact rationals; floats only for sqrt-dependent energies).

For P = 2..PMAX: lambda = (P-1)/P^3, a = 2*lambda-1, C = 2a^2-1, D = 1-C^2.
Rational trace r_n (first coordinate of q^n): r_0 = 1, r_1 = a, r_{n+2} = 2a r_{n+1} - r_n.
Checks:
  (B) 2 r_n^2 - 1 != 0 for all n <= NMAX (no exact mirror hit);
  (C) first k with 2 r_{2k}^2 < 1 exists and k <= P; 0 <= C; 1 < P^2 D; 16 P^2 D >= 36; D <= 16/P^2;
      left (wrong) register energy (x+y)^2/2 at the crossing state <= D, right >= 1-D,
      where x = r_{2k}, y = -sqrt(1-x^2) (the doubled tick turns toward y = -x);
  (A) feeder register formulas: energies (x+-y)^2/2 sum to x^2+y^2 (symbolic spot check);
  (D) quarter average: sum over (x,y),(-y,x),(-x,-y),(y,-x) of (x+y)^2/2 = 2(x^2+y^2).
Also reports the CL text's trigonometric bound 4 arcsin(sqrt(lambda))^2 for comparison.
"""
from fractions import Fraction as Fr
import math, sys

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 300
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 400
worst_ratio = 0.0
fails = []
for P in range(2, PMAX + 1):
    lam = Fr(P - 1, P**3)
    a = 2*lam - 1
    C = 2*a*a - 1
    D = 1 - C*C
    assert D == 16*lam*(1-lam)*(1-2*lam)**2
    if not (C >= 0): fails.append(("C<0", P))
    if not (P*P*D > 1): fails.append(("P2D<=1", P))
    if not (16*P*P*D >= 36): fails.append(("16P2D<36", P))
    if not (D <= Fr(16, P*P)): fails.append(("D>16/P2", P))
    r = [Fr(1), a]
    while len(r) <= max(NMAX, 2*P + 2):
        r.append(2*a*r[-1] - r[-2])
    for n, rn in enumerate(r[:NMAX+1]):
        if 2*rn*rn - 1 == 0:
            fails.append(("mirror", P, n))
    # clock on doubled ticks
    k1 = None
    for k in range(0, P + 1):
        if 2*r[2*k]**2 < 1:
            k1 = k
            break
    if k1 is None or k1 == 0:
        fails.append(("noclock", P)); continue
    # all earlier uncrossed
    if not all(2*r[2*j]**2 > 1 for j in range(k1)):
        fails.append(("notfirst", P))
    x = float(r[2*k1]); y = -math.sqrt(max(0.0, 1 - x*x))
    EL = (x + y)**2/2; ER = (x - y)**2/2
    if not (EL <= float(D) + 1e-15): fails.append(("EL>D", P, EL, float(D)))
    if not (ER >= 1 - float(D) - 1e-15): fails.append(("ER<1-D", P))
    trig = 4*math.asin(math.sqrt(float(lam)))**2
    worst_ratio = max(worst_ratio, EL/float(D))
    if P in (2, 3, 4, 10, 100, PMAX):
        print(f"P={P}: k+1={k1} <= P, D={float(D):.6g}, 16/P^2={16/P/P:.6g}, EL={EL:.3g}, "
              f"P^2D={float(P*P*D):.4f}, trig bound 4asin^2={trig:.3g}")
# (A),(D) symbolic spot checks on rationals
for (x, y) in [(Fr(3,5), Fr(-4,5)), (Fr(1), Fr(0)), (Fr(5,13), Fr(12,13))]:
    EL = (x+y)**2/2; ER = (x-y)**2/2
    assert EL + ER == x*x + y*y
    quad = sum((u+v)**2/2 for (u, v) in [(x, y), (-y, x), (-x, -y), (y, -x)])
    assert quad == 2*(x*x + y*y)
print(f"checked P=2..{PMAX}, trace n<= {NMAX}; max EL/D = {worst_ratio:.4f}; failures: {len(fails)}")
for f in fails[:20]:
    print("FAIL", f)
sys.exit(1 if fails else 0)
