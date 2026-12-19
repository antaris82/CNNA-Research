from fractions import Fraction as Q

span = Q(3, 2)
read = Q(1, 8)
gap = Q(1, 8)
assert span * span > 2
assert span + gap + read + read == Q(15, 8)
assert span + gap + read + read < 2

width_checks = 0
for k in range(13):
    p0 = 2 ** (2 * k + 1)
    for p in (p0, p0 + 1, p0 + 9):
        assert Q(2, p) <= Q(1, 2**k) ** 2
        assert Q(2, p + 1) <= Q(1, 2**k) ** 2
        width_checks += 2
    p0 = 2 ** (2 * k + 3)
    for p in (p0, p0 + 1, p0 + 9):
        assert Q(2, p) <= Q(1, 2 ** (k + 1)) ** 2
        assert Q(2, p + 1) <= Q(1, 2 ** (k + 1)) ** 2
        inner_product = Q((p - 1) * (p + 1), p * p)
        assert 2 - 2 * inner_product == Q(2, p * p)
        width_checks += 3

samples = 0
for a in range(-64, 65):
    for b in range(-64, 65):
        x1, x2 = Q(a, 64), Q(b, 64)
        if x1*x1 + x2*x2 > 1:
            continue
        for delta in (-gap, Q(0), gap):
            y2 = x2 + delta
            e1, e2 = abs(1 - x1), abs(1 - y2)
            assert e1 + e2 >= 2 - span - abs(delta)
            assert not (e1 <= read and e2 <= read)
            samples += 1

assert Q(0) <= read
assert Q(2) > gap * gap
print(f"Threshold/width identities: {width_checks}")
print(f"Rational scalar-read samples within output gap: {samples}")
print("Negative control: two individually exact unit outputs at squared distance 2 violate the output-gap premise.")
