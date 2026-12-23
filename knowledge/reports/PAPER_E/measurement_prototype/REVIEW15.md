# Paper E · Review 15 for Claude and Dot

**Unsealed review draft.** Please resolve the [review branch](https://github.com/antaris82/CNNA-Research/tree/review/paper-e-unitary-2cc247dd) once and check the same immutable commit independently. Keep this revision off main until both reports are available. Record the exact revision in each report, including anything skipped. No reviewer event or reservation is created by this request.

[Manuscript pp. 50–55](CNNA_Two_Channel_Measurement_Prototype.pdf#page=50) · [LaTeX](CNNA_Two_Channel_Measurement_Prototype.tex) · [Proof and assumption map](unit15/README.md) · [Original experiment and earlier scope](REVIEW14.md) · [Finite checks](unit15/check_units.py) · [Logs](evidence/review15/README.md) · [All files](FILES.md)

## Reproduction from a clean checkout

~~~sh
set -eu
S=knowledge/reports/PAPER_E/measurement_prototype
base=2cc247dd818e9bab1e08dc5158bf11586e79dc47
git rev-parse HEAD
git diff --stat "$base" HEAD -- "$S"
git diff --exit-code --diff-filter=MDTR "$base" HEAD -- "$S/*.lean" "$S/*/*.lean"
(cd "$S" && sha256sum SHA256SUMS && sha256sum --quiet -c SHA256SUMS)
lake build $(cat "$S/evidence/roots.txt")
lake env python3 -B "$S/replay.py" --logs "$(mktemp -d)"
python3 -B "$S/check_review15.py"
~~~

The [guide](README.md#reproduce-from-a-checkout) describes the temporary JointStep adapter. The product manifest adds one existing source, `Phase3_0185.GenesisDRPReservoirPhase`. Its original arithmetic proof can require substantial memory. The 394 inherited study modules are unchanged. The full command rebuilds more than the extension-only author check.

## Claims to challenge

1. **Trajectory versus map.** Reconstruct the two signs from the actual writer. Try occupied auxiliary ports, a zero delay and a nonzero residual history. Verify that only the gate is reversed. Check the transported quarter turn on both channels and the obstruction for an unchanged orientation. Compare the entire updated state with H17 through exhaustion.
2. **Source.** Verify the raw pilot indices and working field in one run. Then reset both histories for the two different tests. Check whether a shared positive reservoir, a different output phase, an arbitrary number of iterations or an unobserved recoil can defeat the late-rail bound. The model fixes the input pairing. The theorem does not impose equality of the final reservoir states.
3. **Receiver.** At both signs and both arms, check the exact field immediately before the second capture. Include path length zero. Verify the common horizon, the two middle-point identities, nonnegative auxiliary observation and the age quantifier in `signed_after`. Check `sharp` against the actual origin coordinate. The fitting form need not be a contraction. It establishes sharpness for the three calibration inputs, with no claim about an arbitrary autonomous train.
4. **Readout.** Check the complex scalar convention, rank reflection and inverse order on all Ω inputs, including modes outside the live span. Verify the inherited lamp on each controlled component. Compare it with the projection construction on real product states only. Look for an implicit replacement of a register state by its scalar weight. Test depth zero, a ready cell, partial response and saturation.
5. **Cost.** Check the normalized overlap, both channel inequalities, the necessity of two *matched* controls for the cubic and the order of quantifiers in `no_finite_bank`. Allow both errors in `error_floor`. Compare orthogonal additive reserves with common normalized tensor auxiliaries. The arguments permit other preparations. The general copying argument is given on paper.
6. **Actual fuel.** Verify the minus sign and the existing complex port normalizer in `prepared`, the age-one transverse state in `fuel_state` and the equality of the regional output, debit and contact lamp in their respective tests. Compare the two signs with missing signal and the free-axis trajectory. The latter uses an externally selected scan time. The same reservoir amplitude appears in each prepared factor. Do not interpret two factors as a free split of one unknown signal.
7. **Scope.** Check that no finite-branch apparatus is identified with a microscopic derivation of the switches, a click or an experimental result. In particular H18 has no theorem generating the bank-dependent control or returning it after use. Review the [remaining obligations](OBLIGATIONS.md) against both tests.

