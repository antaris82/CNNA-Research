"""Finite exact cross-check of the static control. Python is outside the proof."""
from fractions import Fraction


def run(x, blocks):
    # Work in threshold units. Independent recurrence for each contact.
    marks, early = [], []
    for _ in range(blocks):
        increments = []
        for amount in (Fraction(81, 674), Fraction(256, 674)):
            x += amount
            bit = int(x >= 1)
            x -= bit
            assert 0 <= x < 1
            increments.append(bit)
        early.append(increments[0])
        marks.append(sum(increments))
    return marks, early


def main():
    blocks = 2050
    half = Fraction(1, 2)
    starts = [Fraction(k, 32) for k in range(32)]
    starts += [half - Fraction(1, 10**12), half + Fraction(1, 10**12)]
    traces = {}
    for x in starts:
        marks, early = run(x, blocks)
        if x == 0:
            assert not any(early)
        total = 0
        for n, mark in enumerate(marks, start=1):
            total += mark
            assert total == (n + int(x >= half)) // 2
        traces[x] = marks
    for x in starts:
        for y in starts:
            opposite = min(x, y) < half <= max(x, y)
            for a, b in zip(traces[x], traces[y]):
                assert (a + b == 1) == opposite
    print(f"{len(starts)**2} preload pairs x {blocks} blocks, exact threshold comparisons passed")
    print(f"zero preload: {sum(traces[0])} double marks, no early marks")


if __name__ == "__main__":
    main()
