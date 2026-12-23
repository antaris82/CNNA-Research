"""Paper E, Sections 7 and 9.3. Run: python3 ordered_heralds.py trials.csv

Supply run,trial,A,B in that order. One row per accepted herald, including
00 and 11. The two bits are already gated and delay-corrected. Each run ID
labels one contiguous group with consecutive integer trial numbers.

Pool counts over comparable runs only. No pair or four-trial window crosses
a run boundary. BA means B at k and A at k+lag. Lags count heralds, not
time. Both margins use only eligible pairs. No gate assignment, noise
subtraction, efficiency correction or significance test is performed.
"""
import argparse
import csv
import re
from collections import deque
from fractions import Fraction


def analyze(stream, exploratory=False):
    reader = csv.reader(stream, strict=True)
    if next(reader, None) != ["run", "trial", "A", "B"]:
        raise ValueError("expected header run,trial,A,B")
    lags = (0, 1, 2, 100, 752) if exploratory else (0, 1, 2)
    runs, history = set(), deque(maxlen=max(4, 1 + max(lags)))
    previous = last_trial = None
    outcomes = dict.fromkeys(("00", "10", "01", "11"), 0)
    pairs = {(order, lag): [0, 0, 0, 0] for order in ("BA", "AB", "AA", "BB")
             for lag in lags if lag or order[0] != order[1]}
    windows = all_a = all_b = 0

    for row in reader:
        line = f"line {reader.line_num}"
        if len(row) != 4:
            raise ValueError(f"{line}: expected four fields")
        run, trial, a, b = row
        if not run or not run.isprintable() or run != run.strip():
            raise ValueError(f"{line}: invalid run identifier")
        if not re.fullmatch(r"[+-]?[0-9]+", trial):
            raise ValueError(f"{line}: expected integer trial number")
        trial = int(trial)
        if a not in ("0", "1") or b not in ("0", "1"):
            raise ValueError(f"{line}: A and B must each be 0 or 1")
        if run != previous:
            if run in runs:
                raise ValueError(f"{line}: run {run!r} reappears after a different run")
            runs.add(run)
            history.clear()
        elif trial != last_trial + 1:
            raise ValueError(f"{line}: expected trial {last_trial + 1} in run {run!r}")
        previous, last_trial = run, trial

        outcomes[a + b] += 1
        a, b = int(a), int(b)
        history.appendleft((a, b))
        for lag in lags:
            if lag >= len(history):
                break
            old_a, old_b = history[lag]
            for order, first, second in (("BA", old_b, a), ("AB", old_a, b),
                                         ("AA", old_a, a), ("BB", old_b, b)):
                if not lag and order[0] == order[1]:
                    continue
                counts = pairs[order, lag]
                counts[0] += 1
                counts[1] += first
                counts[2] += second
                counts[3] += first * second
        if len(history) >= 4:
            windows += 1
            all_a += all(history[j][0] for j in range(4))
            all_b += all(history[j][1] for j in range(4))

    if not runs:
        raise ValueError("no herald rows")
    return len(runs), outcomes, pairs, (windows, all_a, all_b)


def rates(counts):
    """Joint frequency and ratio to the product of eligible marginal frequencies."""
    n, first, second, joint = counts
    return (Fraction(joint, n) if n else None,
            Fraction(joint * n, first * second) if first and second else None)


def display(value):
    return "undefined" if value is None else f"{value} ({float(value):.8f})"


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("csv_path")
    parser.add_argument("--exploratory", action="store_true", help="Also count lags 100 and 752.")
    args = parser.parse_args()
    try:
        with open(args.csv_path, encoding="utf-8-sig", newline="") as stream:
            n_runs, outcomes, pairs, (windows, all_a, all_b) = analyze(stream, args.exploratory)
    except (OSError, ValueError, csv.Error) as error:
        parser.error(str(error))

    print(f"runs={n_runs} trials={sum(outcomes.values())}", outcomes)
    print("order lag pairs first second joint   joint/pairs   normalized")
    for (order, lag), counts in pairs.items():
        joint_rate, ratio = rates(counts)
        print(order, lag, *counts, " ", display(joint_rate), " ", display(ratio))
    # Overlapping windows count separately. Four 11 rows contribute to both arms.
    print(f"windows_of_four={windows} all_A={all_a} all_B={all_b} sum={all_a+all_b}")


if __name__ == "__main__":
    main()
