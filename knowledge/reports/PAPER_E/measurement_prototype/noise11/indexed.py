"""Count B to A at original update indices. Gaps are allowed. No gate or loss correction."""
import argparse
import csv
from collections import deque
from fractions import Fraction
from pathlib import Path
import re

LAGS = (100, 752)


def analyze(stream):
    rows = csv.reader(stream, strict=True)
    if next(rows, None) != ["run", "trial", "A", "B"]:
        raise ValueError("expected run,trial,A,B")
    runs, queue, earlier = set(), deque(), {}
    active = None
    counts = {lag: [0, 0, 0, 0] for lag in LAGS}
    for row in rows:
        at = f"line {rows.line_num}"
        if len(row) != 4:
            raise ValueError(f"{at} expected four fields")
        run, label, a, b = row
        if not run or run != run.strip() or not run.isprintable():
            raise ValueError(f"{at} invalid run")
        if not re.fullmatch(r"[+-]?[0-9]+", label) or a not in ("0", "1") or b not in ("0", "1"):
            raise ValueError(f"{at} require integer trial and binary A,B")
        k = int(label)
        if active != run:
            if run in runs:
                raise ValueError(f"{at} repeated run")
            runs.add(run)
            active = run
            queue.clear()
            earlier.clear()
        if queue and queue[-1] >= k:
            raise ValueError(f"{at} indices must increase")
        while queue and queue[0] < k - max(LAGS):
            del earlier[queue.popleft()]
        for lag in LAGS:
            if k - lag in earlier:
                left = earlier[k - lag]
                c = counts[lag]
                c[0] += 1
                c[1] += left
                c[2] += int(a)
                c[3] += left * int(a)
        queue.append(k)
        earlier[k] = int(b)
    if not runs:
        raise ValueError("no trials")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    args = parser.parse_args()
    with args.csv.open(newline="", encoding="utf-8") as file:
        stats = analyze(file)
    print("lag eligible B A BA G")
    for lag, (n, b, a, ba) in stats.items():
        g = Fraction(n * ba, b * a) if b and a else "undefined"
        print(lag, n, b, a, ba, g)


if __name__ == "__main__":
    main()
