"""Reproduce the finite tables, rounding checks and countercontrols with Python alone."""
import csv
from io import StringIO
from pathlib import Path
from subprocess import check_output
import sys

here = Path(__file__).resolve().parent

def run(name, *args):
    return check_output([sys.executable, str(here / name), *args], cwd=here, text=True)

def results(raw):
    rows = list(csv.DictReader(StringIO(raw)))
    for row in rows:
        del row["bits"]
    return rows

first = run("fixed_intervals.py")
if first != (here / "fixed_intervals.csv").read_text():
    raise SystemExit("Mismatch in primary enclosure table")
extra = run("fixed_intervals.py", "--extra")
if results(first) != results(extra):
    raise SystemExit("Increasing precision changed a reported value")
print(len(results(first)), "rows agree at both precision schedules")
for script, name in (("net_bound.py", "chords.log"), ("recontact_burst.py", "burst.log")):
    generated = run(script)
    if generated != (here.parent / "evidence" / name).read_text():
        raise SystemExit("Mismatch in "+name)
    print(generated.rstrip())
