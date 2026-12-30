Countercheck uses only synthetic temporary Git objects. Run from a checkout of proposal 613cab9ee05b6affff676e57d78f4cb058b6c0bb:

    python3 -B /path/to/adverse_daily.py

The script imports the original proposals papers/X.1/Daily/observe.py from the current working directory. Expected output records the accepted partial-predecessor counterexample. No repository mutation outside the isolated temporary synthetic fixture.
