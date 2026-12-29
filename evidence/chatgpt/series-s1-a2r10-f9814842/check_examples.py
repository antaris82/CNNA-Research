"""Independent finite checks for A.2, E.2 and F.1. Use Python 3.11+ without -O."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext, ROUND_CEILING
from math import floor

if not __debug__:
    raise RuntimeError("Enable assertions")

def outlet():
    with localcontext() as ctx:
        ctx.prec = 70
        for q in range(2, 201):
            lam = F((q+1)-q, (q+1)*q)*(1-F(1, q*q))
            assert lam == F(q-1, q**3) and 0 < lam <= F(1, 8)
            a = 2*(2*lam-1)**2-1
            assert a == 1-8*lam*(1-lam) and F(1, 8) <= a < 1
            assert 1-a*a == 16*lam*(1-lam)*(1-2*lam)**2
            y = D(a.numerator)/a.denominator
            n = int((-D(2).ln()/(y*y).ln()).to_integral_value(rounding=ROUND_CEILING))
            # The proposed n is checked by two exact integer comparisons.
            assert 2*pow(a.numerator, 2*n) <= pow(a.denominator, 2*n)
            assert 2*pow(a.numerator, 2*n-2) > pow(a.denominator, 2*n-2)
    print("A.2  q=2,...,200, exact half-energy thresholds verified")

def five_power(z, k):
    d, r = divmod(z.denominator, 5**k)
    return r == 0 and d % 5 != 0

def control(blocks=512):
    c, s = F(-3, 5), F(4, 5)
    eta = c**4/(1+c**4)
    assert c*c+s*s == 1 and eta == F(81, 706)
    # Independent second-order recurrence for powers of -3+4i.
    a, b = [1, -3], [0, 4]
    for seq in (a, b):
        for m in range(2, 2*blocks+1):
            seq.append(-6*seq[-1]-25*seq[-2])
        assert all(t % 5 for t in seq[1:])
    x, y = F(1), F(-1)
    totals, credit = [F(0), F(0)], [F(0), F(0)]
    count = [0, 0]
    for j in range(blocks):
        dose = [x*x/2, y*y/2]
        assert sum(dose) == 1
        assert dose[0] == (1+F(b[2*j], 5**(2*j)))/2
        if j == 1:
            assert (x, y) == (F(1, 5), F(7, 5))
            assert dose == [F(1, 50), F(49, 50)]
        n = j+1
        for i in range(2):
            early = totals[i] + eta*dose[i]
            assert early.denominator > 1 and five_power(early, 2*j)
            totals[i] += dose[i]
            assert totals[i].denominator > 1 and five_power(totals[i], 2*n-2)
            for part in (eta, 1-eta):
                credit[i] += part*dose[i]
                spent = floor(credit[i])
                credit[i] -= spent
                count[i] += spent
                assert 0 < credit[i] < 1
            assert count[i] == floor(totals[i])
        assert totals[0] == F(n, 2)+(c-F(a[2*n-1], 5**(2*n-1)))/(4*s)
        assert sum(totals) == n and sum(count) == n-1
        x, y = c*x-s*y, s*x+c*y
    print("E.2 ", blocks, "blocks, both arms, both contacts, exact counts", count)

def train():
    x = (1,-1,-1,-1,1,1,1,-1,1,1,-1,1)
    y = (1,-1,-1,1,1,-1,-1,-1,-1,1,-1,1)
    def lag(w, j):
        return sum(a*b for a,b in zip(w, w[j:]))
    def read(w):
        t = 0
        for a in w[:4]:
            z = -F(3, 4)*a+F(7, 32)*t
            t = -2*a-F(3, 4)*t
        return z
    assert len(x) == len(y) == 12
    assert all(lag(x,j) == lag(y,j) for j in range(len(x)+1))
    assert all(a*a == b*b == 1 for a,b in zip(x,y))
    assert (read(x),read(y)) == (F(157,256),F(-227,256))
    assert read(y)**2-read(x)**2 == F(105,256)
    print("F.1  all lags equal, signed reads and energy gap verified")

if __name__ == "__main__":
    outlet()
    control()
    train()
