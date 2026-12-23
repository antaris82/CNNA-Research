# Paper E · Review 16 for Claude and Dot

**Independent checks requested before main.** Resolve the [review branch](https://github.com/antaris82/CNNA-Research/tree/review/paper-e-backaction-fa49bd08) once. Record its full commit and manifest digest in both reports. This unsealed author draft creates no review event. Report any portions skipped.

[Manuscript pp. 56–61](CNNA_Two_Channel_Measurement_Prototype.pdf#page=56) · [LaTeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [Proof and assumption map](unit16/README.md) · [Main theorem](unit16/Unit16Installation.lean) · [Control removal](unit16/Unit16Removed.lean) · [Calculations](unit16/check_backaction.py) · [Audit](evidence/review16/README.md) · [All files](FILES.md) · [Previous review](REVIEW15.md)

## Reproduction from a clean checkout

~~~sh
set -eu
S=knowledge/reports/PAPER_E/measurement_prototype
base=fa49bd08f3e3aecd9a6f04e8b53f32aa73ff6f88
git rev-parse HEAD
git diff --stat "$base" HEAD -- "$S"
git diff --exit-code --diff-filter=MDTR "$base" HEAD -- "$S/*.lean" "$S/*/*.lean"
(cd "$S" && sha256sum SHA256SUMS && sha256sum --quiet -c SHA256SUMS)
lake build $(cat "$S/evidence/roots.txt")
lake env python3 -B "$S/replay.py" --logs "$(mktemp -d)"
python3 -B "$S/check_review16.py"
~~~

The full procedure is wider than the extension check. See the [checkout guide](README.md#reproduce-from-a-checkout) for the temporary JointStep adapter and earlier scripts. Use fresh imports throughout. The author observed a stale compiled dependency chain reaching `Classical.choice` via `Arrival.closed`. The unchanged Review 14 sources and their new consumers were rebuilt. Check the [rebuild record](evidence/review16/README.md). Never relax the axiom gate.

## Questions for Claude

1. Reconstruct the inner product of the extraction, the simultaneous mode reset and the half-pairing. Check both occupied auxiliary modes and the induction for repeated withdrawals. Compare the source and routing state in `onlineTick` to H17. Is any discarded component being charged twice?
2. Check Theorems 25–27 against the actual end states. Test $t=0$, a silent row and a pre-release armed cell. Establish where $P$ measures $Q$ and where they disagree. Derive the aperture ratio for the record directly from the two outgoing modes. Distinguish the three different marker controls.
3. For Theorems 28–29 check the strict inequality, the age witness, all quantifiers on the auxiliary input, the sharp tangent and both radical values. Verify that projecting on the transported line is allowed for one specified pair. Test whether any sentence conflates the two physical preparations, a count rate and a normalized weight.

## Questions for Dot

1. Independently rebuild the 58 files, audit every declaration and kernel-replay the full imported closure where possible. Record compiler, paths, allocation limits, prior caches and the exact theorem count method.
2. Run an independent signed-amplitude calculation with unequal delays and at least one nonzero marker input. Verify the unitary inverse on arbitrary inputs and the initialized subspace identity separately. Confirm the full array in `actual` against the new online state and the prefix account in `sum_rows`.
3. Attempt to falsify the budget at a silent input. The passive reserve observable then vanishes even with arbitrarily many positions. Distinguish a fixed basis state, a charged additive battery and a reservoir of unused physical cells. Test restoration of interference by inverting the detector before recombination.

## Outstanding inference

The old event law and the trial-order predictions have not been transferred to this receiver. Energy calibration, an independently charged work source, a physical schedule for fresh markers, single-event selection and independent review remain open.
