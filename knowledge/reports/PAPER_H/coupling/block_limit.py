"""Check the radial orbit span of BLOCK_LIMIT.md with exact rational Gram projections."""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

folder = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'passages'
sys.path.insert(0, str(folder))
sys.dont_write_bytecode = True
from grid import N, add, child, mirror, profile, sector, unit


def classes(widths, probe):
    # The upper zero edge points to the lower site in grid.py.
    cells = {}
    for site in [0, 1]:
        for label in range(max(widths)):
            band = next(k for k in widths if label < k)
            singleton = label if (site, label) in [(0, 0), probe] else None
            cells.setdefault((site, band, singleton), []).append(label)
    return [(site, labels) for (site, _, _), labels in cells.items()]


def columns(cells, widths):
    for site, labels in cells:
        for k in (0, *widths):
            if k and (site, labels) == (0, [0]):
                continue
            x = {}
            for i in labels:
                e = unit(site, i)
                z = add(profile(site, i, k), -1, e) if k else e
                x = add(x, 1, z)
            yield (site, labels[0], k), x


def check(widths, probe):
    basis = list(columns(classes(widths, probe), widths))
    assert len(basis) <= 2 * (len(widths)+1) * (len(widths)+2)
    assert any(v == unit(*probe) for _, v in basis)
    # Distinct diagnostic coordinates give triangular pivots in this order.
    checked = 0
    for site in (0, 1):
        for p in widths:
            mirrors = [mirror(sector(site, p))]
            for m in widths:
                if m >= p:
                    mirrors.append(mirror([c for i in range(p) for c in child(site, i, m)]))
            for apply in mirrors:
                for _, x in basis:
                    y = apply(x)
                    for pivot, col in basis:
                        assert col[pivot] == 1
                        if pivot in y:
                            y = add(y, -y[pivot], col)
                    assert not y, (widths, site, p, probe, y)
                    checked += 1
    return checked


if __name__ == '__main__':
    total = sum(check(widths, probe)
                for widths in [(2,), (2, N), (3, 5, N), (2, 3, 6), (4, 6, N)]
                for probe in [(0, 0), (0, 1), (1, 1)])
    print(f'PASS {total} exact reflection-column checks, including skipped widths')
