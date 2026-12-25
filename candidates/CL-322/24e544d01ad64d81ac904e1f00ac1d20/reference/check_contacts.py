"""Cross-check Demo CSV with the unreduced two-amplitude recurrence.

The checker uses cumulative energy and its exact integer part. It does not import
the Lean implementation or reuse its residual numerators. It is not a proof.
"""
import csv
from math import isqrt
from pathlib import Path
import sys


def floor_quad(x: int, y: int, den: int) -> int:
    """Exact floor of (x + y sqrt(7))/den for integer coefficients, den > 0."""
    radical = isqrt(7*y*y)
    # Negative nonzero radicals are never integral.
    if y < 0:
        radical = -1 - radical
    return (x + radical) // den


def least_gain(x: int, y: int, den: int, integer_part: int) -> int:
    """Ceiling of the reciprocal of the positive fractional part, by conjugation."""
    a = x - integer_part * den
    norm = a*a - 7*y*y
    if norm == 0:
        raise ArithmeticError("Zero margin")
    sign = 1 if norm > 0 else -1
    return -floor_quad(-sign*den*a, sign*den*y, abs(norm))


def verify(filename: Path) -> tuple[int, int, tuple]:
    a, b, c, d = 1, 0, -1, 0
    totals = [(0, 0), (0, 0)]
    den = 2
    count, bound, witness = 0, 0, ()
    with filename.open(newline="") as src:
        rows = csv.reader(src)
        if next(rows) != ["k","A_full","A_early","A_late","B_full","B_early","B_late"]:
            raise ValueError("Unexpected header")
        for k, row in enumerate(rows):
            if a*a + 7*b*b + c*c + 7*d*d != den or a*b + c*d != 0:
                raise ValueError(f"Norm violation at block {k}")
            expected = [str(k)]
            for i, (p, q) in enumerate(((a, b), (c, d))):
                x, y = totals[i]
                u, v = p*p + 7*q*q, 2*p*q
                before = floor_quad(x, y, den)
                middle = floor_quad(337*x + 81*u, 337*y + 81*v, 337*den)
                after = floor_quad(x+u, y+v, den)
                if not before <= middle <= after <= before+1:
                    raise ValueError(f"Not a binary output at block {k}, arm {i}")
                for label, required in [
                    ("early", least_gain(337*x+81*u, 337*y+81*v, 337*den, middle)),
                    ("late", least_gain(x+u, y+v, den, after)),
                ]:
                    if required > bound:
                        bound, witness = required, (k, "AB"[i], label)
                expected.extend("true" if bit else "false" for bit in
                                (after-before, middle-before, after-middle))
                totals[i] = (16*(x+u), 16*(y+v))
            if row != expected:
                raise ValueError(f"Mismatch at block {k}: {row} vs {expected}")
            count += 1
            a, b, c, d = -3*a - 7*d, -3*b - c, 7*b - 3*c, a - 3*d
            den *= 16
    if count == 0:
        raise ValueError("Empty trace")
    return count, bound, witness


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("sample.csv")
    blocks, gain, where = verify(path)
    print(f"{blocks} blocks checked, all six bits agree")
    print(f"least integer normalized gain for all margins={gain}, attained at {where}")
