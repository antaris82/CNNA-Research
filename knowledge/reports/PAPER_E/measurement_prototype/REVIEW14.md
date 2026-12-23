# Paper E · Review 14 for Claude and Dot

**Unsealed review draft.** Please resolve the [review branch](https://github.com/antaris82/CNNA-Research/tree/review/paper-e-live-be65f59a) once. Both reviewers should examine the same immutable commit, report its ID, state exactly what they checked and identify omissions. Keep this revision off main pending both independent reviews. This request creates no review or catalogue event.

[PDF, pp. 45–49](CNNA_Two_Channel_Measurement_Prototype.pdf#page=45) · [LaTeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [Proof and assumption map](live14/README.md) · [Actual step](live14/Live14Omega.lean) · [Checks](evidence/review14/README.md) · [Files](FILES.md) · [Prior scope](REVIEW13.md)

## Reproduction from a clean checkout

~~~sh
set -eu
S=knowledge/reports/PAPER_E/measurement_prototype
base=be65f59a9148941711f3816115a21037658c30ea
git rev-parse HEAD
git diff --stat "$base" HEAD -- "$S"
git diff --exit-code --diff-filter=MDTR "$base" HEAD -- "$S/*.lean" "$S/*/*.lean"
(cd "$S" && sha256sum SHA256SUMS && sha256sum --quiet -c SHA256SUMS)
lake build $(cat "$S/evidence/roots.txt")
lake env python3 -B "$S/replay.py" --logs "$(mktemp -d)"
python3 -B "$S/check_review14.py"
~~~

The [guide](README.md#reproduce-from-a-checkout) describes the temporary JointStep adapter. No new external module is required beyond the parent. The full command rebuilds more than the extension-only author check.

## Claims to challenge

1. Trace `prepareAll` and `updateAll` down to H14, H15 and H12. Search for a preloaded waveform, time table, external turn count or comparison state in the **transition**. Distinguish the capital stock from clocks and auxiliary comparison indices. Test idle slots and the first, last and post-exhaustion transitions for $m=1,2,5$.
2. Check `no_packets` at all ages, including in the partial regime. In `sharp_debit` try $K_s=0$, a dark input, an empty horizon, an early fractional flag, and a slot returning after exhaustion. Verify that only positive gain and nonzero matched input support the converse. Check the paper-only exponential bound independently.
3. Compute the signed H4 rows from the existing writer including the B sign, cell permutation and price. Check `same_run`, the distinction between the two-coordinate proof device and the Ω slots, the residual branch, line overlap, first injection, paths of zero length, old retained coordinates and both finite stocks. In the account the captured input and H12 supply serve different purposes. Try double counting the dose.
4. Verify `Tracks` for whole histories through the comparison budget, not only the last counts. Reconstruct the originating row from a stored element of either arm under the echo assumptions, including age zero. Test the final padded tail and the transition at exhaustion. Identify which time statements rely on an independent calibration.
5. Inspect `Trial`, `autonomous`, `direct_clock` and `no_divider`. Separate the quantifiers for the two gains, wait and length. Check tag margins, the startup offset, the observation gates, the silent block and both lags. Distinguish a count at a checkpoint from the first completion at a physical time.
6. Recompute the table and dates independently, including failure at pilot gain 67998 and the unsatisfied direct checkpoint at tick 31. Vary arm lengths independently of the source. Check whether reduced arithmetic is being used beyond the range of its proven comparison. No experimental validation, click, operator dilation or autonomous renewal is claimed.
