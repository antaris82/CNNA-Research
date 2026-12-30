# X.1 · Replaying a daily observation

[Active instructions 8–12](job-appendix.md#vorgeschlagener-zusatz-zum-auftrag) · [Frozen first report](https://github.com/antaris82/CNNA-Research/blob/bbeeba2b3ba08aa85af945356c761bd6c27bf7da/papers/reports/2026-12-30.md) · [Daily archive](https://github.com/antaris82/CNNA-Research/tree/reports/papers-daily/papers/reports)

The [editor’s decision](https://github.com/antaris82/CNNA-Research/issues/76#issuecomment-8215829961) activated the numbered instructions on 30 December 2026. The original amendment file retains its review heading. The daily report runs at 05:00 Europe/Berlin. The first scheduled run with these instructions is 31 December. Only the report archive receives daily changes.

Use Python 3.11 or later with the Europe/Berlin time zone and Git. Set REPO to a full local repository which contains the archive commit, the tip objects named in the current and previous snapshots and their histories. A checkout of the default branch alone can lack objects. Work from an isolated clone. Resolve any missing objects from the original repository by their exact IDs before repeating the test.

    python3 -B observe.py "$REPO" bbeeba2b3ba08aa85af945356c761bd6c27bf7da 2026-12-30 > local.json
    diff -u pilot.json local.json
    python3 -B test_observe.py
    python3 -B test_pilot_followup.py "$REPO"

The pilot reads the inline list only at its original immutable commit. Subsequent observations use the two existing tables and a short marker in the report. Use the archive commit that actually wrote that day's files. The archive commit belongs to the replay record and is first available after the write.

    python3 -B observe.py "$REPO" "$ARCHIVE_COMMIT" "$BERLIN_DATE"

The reader walks all parents from every archived tip without a date cutoff on traversal. A single SHA can be on several branches. Membership is counted independently for each named branch. Newness compares unions of reachable IDs at two snapshots. The gap and overlap fields compare two reporting windows. They are null for the starting inventory. Counts of older arrivals on main can overlap the count of older commits first seen anywhere. A first observation of a SHA does not establish a push time.

The script reads Git objects and prints a local result. Unknown inputs give a nonzero exit. The tests include a temporary Git repository with a subsequent TSV report, an older arrival and a shared tip. They also cover UTC boundaries, clock changes, missing or repeated rows and incomplete metadata. The test data do not describe the project.

**Scope.** The checker verifies the archived SHA sets and flags against the recorded tips. It cannot certify that GitHub listed every live ref, reconstruct an intermediate deletion, evaluate a claim, infer the author of an idea or validate the text of a review. The register comparison on page 12 is a separate check in the [review packet](https://github.com/antaris82/CNNA-Research/blob/9c9c869710d63483c5fd01ec338f561e8ddb026a/evidence/chatgpt/xy-split-v2-097792eb/README.md). Historical study counts remain in [Study](../Study/README.md).

## Previous reports

The marker binds the current ref and commit tables and the previous ref table by three SHA-256 digests. The reader checks the preceding dated report against its tables and replays its commit list using the preceding two sets of tips. A stray ref file with a missing or partial report stops the observation. The immutable pilot is recognized by the fingerprints of all three original files. The initial inventory supplies only an endpoint. Keep a stable pseudonym across dates for each redacted reference. The reader cannot infer an undisclosed name change.

The regression covers a partial report that left a ref file, missing or duplicate metadata, a wrong linked table, the wrong earlier date and wrong flags even when a new digest is supplied. The separate continuation test uses an isolated local clone. It simulates unchanged tips after the pilot, checks the 5,905-second overlap and rejects a modified pilot or current table. It supplies no live measurements for 31 December.

## Program identity for the daily job

[Exact reader](https://github.com/antaris82/CNNA-Research/blob/86df2c55a26c03a63b69128bd692952b0ee03d53/papers/X.1/Daily/observe.py). In a full clone with that commit available, use an empty private directory for CHECK and check the file before execution.

    git -C "$REPO" show 86df2c55a26c03a63b69128bd692952b0ee03d53:papers/X.1/Daily/observe.py > "$CHECK/observe.py"
    (cd "$CHECK" && printf '%s  observe.py\n' d6b7a5727a8e934a76d3f3730b5d4fdab8f725155fe84c6a1d05747830fb0624 | sha256sum --check -) &&
        python3 -I -B "$CHECK/observe.py" "$REPO" "$ARCHIVE_COMMIT" "$BERLIN_DATE"

The routine readback of the daily archive remains independent. If the optional reader cannot be verified or run, record the missing check.
