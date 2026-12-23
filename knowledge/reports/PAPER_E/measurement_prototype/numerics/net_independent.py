"""Independent short-arc certificates for H11, manuscript section 8.11.

Represent Z^k by (x+i*sqrt(7)*y)/S. Each downward rounding injects
less than sqrt(8)/S in modulus. Multiplication by Z is isometric since
31^2 + 7*3^2 = 32^2. The cumulative error is at most 3*k/S, which
also bounds either coefficient error. All comparisons use integers.
"""
from fractions import Fraction as Q

S = 1 << 128
P = Q(3033, 1024)
# Input powers and claimed maximum interval lengths from Recurrence.md.
cases = [
    (2, 37, 13, 1600),
    (50, 376, 3171, 2837600),
    (200, 376, 4675, 16163200),
    (280*P, 5051, 50134, 732304950),
    (1995*P, 497417, 70338, 53678964230),
    (20000*P, 1130459, 70338, 1138132207758),
]

def main():
    wanted = {k for _, q, b, _ in cases for k in (q, b)}
    samples = {}
    x, y = S, 0
    for k in range(1, max(wanted) + 1):
        x, y = (-31*x - 21*y)//32, (3*x - 31*y)//32
        if k in wanted:
            samples[k] = x, y

    print("gain q b B H BH max_squared_chord_ratio_ppm_upper")
    for g, q, b, expected in cases:
        u, v = g.numerator, g.denominator
        limit = 7*v*v*S*S
        largest = 0
        for k, sign in ((q, 1), (b, -1)):
            x, y = samples[k]
            e = 3*k
            if sign*y <= e:
                raise ArithmeticError(("orientation", g, k))
            # Compare squared distance directly with 7/(64*g^2).
            upper = 64*u*u*((abs(x-S)+e)**2 + 7*(abs(y)+e)**2)
            if upper >= limit:
                raise ArithmeticError(("chord", g, k))
            largest = max(largest, upper)
        B, H = 2*(q+b), (8*u+v-1)//v
        if B*H != expected or H*v < 8*u:
            raise ArithmeticError(("length", g, B, H))
        print(g, q, b, B, H, B*H, (10**6*largest+limit-1)//limit)

if __name__ == "__main__":
    main()
