"""Run: python3 test_ordered_heralds.py ../evidence/completions_9.csv

Only this synthetic check omits block 0, the explicitly silent startup.
It assigns one trial to each active block and ignores raw completion times.
The evidence file is a simulation, not an ordered experimental record.
"""
import csv
import io
import sys
import unittest
from fractions import Fraction
from pathlib import Path

from ordered_heralds import analyze, display, rates

EVIDENCE = Path(__file__).resolve().parents[1] / "evidence" / "completions_9.csv"
HEADER = "run,trial,A,B\n"


def read(rows):
    return analyze(io.StringIO(HEADER + rows))


class TestOrderedHeralds(unittest.TestCase):
    def test_synthetic(self):
        with EVIDENCE.open(encoding="utf-8", newline="") as stream:
            rows = list(csv.DictReader(stream))
        self.assertEqual([r["block"] for r in rows], list(map(str, range(6000))))
        self.assertEqual(rows[0]["arm"], "")
        self.assertTrue(all(r["arm"] in ("A", "B") for r in rows[1:]))
        lines = [f"model,{r['block']},{int(r['arm']=='A')},{int(r['arm']=='B')}\n"
                 for r in rows[1:]]
        runs, outcomes, pairs, four = read("".join(lines))
        self.assertEqual(runs, 1)
        self.assertEqual(outcomes, {"00": 0, "10": 2999, "01": 3000, "11": 0})
        self.assertEqual(four, (5996, 0, 0))
        self.assertEqual(pairs, {
            ("BA", 0): [5999, 3000, 2999, 0], ("AB", 0): [5999, 2999, 3000, 0],
            ("BA", 1): [5998, 2999, 2999, 1391], ("AB", 1): [5998, 2999, 2999, 1391],
            ("BA", 2): [5997, 2999, 2999, 2749], ("AB", 2): [5997, 2998, 2998, 2748],
            ("AA", 1): [5998, 2999, 2999, 1608], ("BB", 1): [5998, 2999, 2999, 1608],
            ("AA", 2): [5997, 2998, 2999, 250], ("BB", 2): [5997, 2999, 2998, 250],
        })
        print(f"Rotating, 5998 adjacent pairs: AA={pairs['AA', 1][3]} BB={pairs['BB', 1][3]}")
        more = analyze(io.StringIO(HEADER + "".join(lines)), exploratory=True)
        self.assertEqual(more[3], four)
        for key in pairs:
            self.assertEqual(more[2][key], pairs[key])
        for lag, n, joint in ((100, 5899, 42), (752, 5247, 3)):
            counts = more[2]["BA", lag]
            self.assertEqual((counts[0], counts[3]), (n, joint))
        # Section 7 fixes M=2047 anchors. Lag l therefore needs M+l active rows.
        for lag, joint in enumerate((0, 474, 939)):
            counts = read("".join(lines[:2047 + lag]))[2]["BA", lag]
            self.assertEqual((counts[0], counts[3]), (2047, joint))

    def test_equal_split_parity(self):
        # Empty balances give 00,11,... . Staggering them gives 10,01,... .
        # Delete B in trial 1 and A in trial 5 or 4. Never remove the two rows.
        for mode, pattern in (("empty", ("00", "11")), ("staggered", ("10", "01"))):
            for loss in (False, True):
                rows = []
                for i in range(8):
                    a, b = pattern[i % 2]
                    if loss and i == 1:
                        b = "0"
                    if loss and i == (5 if mode == "empty" else 4):
                        a = "0"
                    rows.append(f"x,{i},{a},{b}\n")
                _, outcomes, pairs, _ = read("".join(rows))
                self.assertEqual(outcomes["00"], 4 if mode == "empty" else 2 * loss)
                for order in ("AA", "BB"):
                    self.assertEqual(pairs[order, 1][0], 7)
                    self.assertEqual(pairs[order, 1][3], 0)
                    self.assertEqual(pairs[order, 2][0], 6)
                print(f"50:50 {mode}, deletions={loss}, 7 adjacent pairs: "
                      f"AA={pairs['AA', 1][3]} BB={pairs['BB', 1][3]}")

    def test_empty_and_double_rows(self):
        _, outcomes, pairs, four = read("x,3,0,1\nx,4,0,0\nx,5,1,0\nx,6,1,1\n")
        self.assertEqual(list(outcomes.values()), [1, 1, 1, 1])
        self.assertEqual(pairs["BA", 1], [3, 1, 2, 0])
        self.assertEqual(pairs["AB", 1], [3, 1, 1, 1])
        self.assertEqual(rates(pairs["BA", 2]), (Fraction(1, 2), 1))
        self.assertEqual(rates(pairs["AB", 1]), (Fraction(1, 3), 3))
        self.assertEqual(four, (1, 0, 0))

    def test_boundaries_and_overlapping_windows(self):
        _, _, pairs, four = read("".join(f"{run},{i},1,1\n"
                                        for run, n in (("a", 5), ("b", 2))
                                        for i in range(n)))
        self.assertEqual(pairs["BA", 1], [5] * 4)
        self.assertEqual(pairs["AB", 2], [3] * 4)
        self.assertEqual(four, (2, 2, 2))

    def test_zero_denominators(self):
        pairs = read("x,1,0,1\ny,4,1,0\n")[2]
        self.assertEqual(rates(pairs["BA", 1]), (None, None))
        self.assertEqual(rates(read("x,1,0,0\n")[2]["BA", 0]), (0, None))
        self.assertEqual(display(None), "undefined")

    def test_invalid_input(self):
        bad = ["", "\n", "x,1,0,1\n\nx,2,1,1\n", ",1,1,1\n", "x,1.0,1,1\n",
               "x,1,2,1\n", "x,0,1,\n", "x,0,11\n", "x,1,1,0,1\n", '"x,1,1,1\n',
               "x,1,1,0\ny,2,1,1\nx,2,0,0\n"]
        bad += [f"x,2,0,0\nx,{trial},1,0\n" for trial in (1, 2, 4)]
        for rows in bad:
            with self.subTest(rows=rows), self.assertRaises((ValueError, csv.Error)):
                read(rows)
        with self.assertRaises(ValueError):
            analyze(io.StringIO("run,trial,B,A\nx,2,0,0\n"))


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        EVIDENCE = Path(sys.argv.pop(1))
    unittest.main()
