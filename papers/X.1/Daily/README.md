# X.1 · Replaying a daily observation

[Proposed change to the existing job](job-appendix.md) · [Frozen first report](https://github.com/antaris82/CNNA-Research/blob/bbeeba2b3ba08aa85af945356c761bd6c27bf7da/papers/reports/2026-12-30.md) · [Daily archive](https://github.com/antaris82/CNNA-Research/tree/reports/papers-daily/papers/reports)

Use Python 3.11 or later with the Europe/Berlin time zone and Git. Set REPO to a full local repository which contains the archive commit, the tip objects named in the current and previous snapshots and their histories. A checkout of the default branch alone can lack objects. Work from an isolated clone. Resolve any missing objects from the original repository by their exact IDs before repeating the test.

    python3 -B observe.py "$REPO" bbeeba2b3ba08aa85af945356c761bd6c27bf7da 2026-12-30 > local.json
    diff -u pilot.json local.json
    python3 -B test_observe.py

The pilot reads the inline list only at its original immutable commit. Subsequent observations use the two existing tables and a short marker in the report. Use the archive commit that actually wrote that day's files. The archive commit belongs to the replay record and is first available after the write.

    python3 -B observe.py "$REPO" "$ARCHIVE_COMMIT" "$BERLIN_DATE"

The reader walks all parents from every archived tip without a date cutoff on traversal. A single SHA can be on several branches. Membership is counted independently for each named branch. Newness compares unions of reachable IDs at two snapshots. The gap and overlap fields compare two reporting windows. They are null for the starting inventory. Counts of older arrivals on main can overlap the count of older commits first seen anywhere. A first observation of a SHA does not establish a push time.

The script reads Git objects and prints a local result. Unknown inputs give a nonzero exit. The tests include a temporary Git repository with a subsequent TSV report, an older arrival and a shared tip. They also cover UTC boundaries, clock changes, missing or repeated rows and incomplete metadata. The test data do not describe the project.

**Scope.** The checker verifies the archived SHA sets and flags against the recorded tips. It cannot certify that GitHub listed every live ref, reconstruct an intermediate deletion, evaluate a claim, infer the author of an idea or validate the text of a review. The register comparison on page 12 is a separate check in the [review packet](../../../evidence/chatgpt/xy-split-6e37090c/README.md). Historical study counts remain in [Study](../Study/README.md).
