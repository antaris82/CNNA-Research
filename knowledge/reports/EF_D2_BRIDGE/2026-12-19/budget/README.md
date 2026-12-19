# CL-179 · Paper F · Finite cost of the positive reference increment

**19 December 2026. Unsealed native research draft.** [FiniteReferenceBudgetDraft.lean](FiniteReferenceBudgetDraft.lean) gives a finite obstruction to repeatedly paying a particular sampling weight from a bounded supply of fresh energy. Review and integration remain separate. The canonical database determines workflow status.

## Result and paper placement

Paper F should present this after the reference increment from [EF Born and Time §2](../../../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/EF_Born_and_Time.md). Cite D2 for [CL-104](../../../../../PHASE_III/Phase3_0212/CL104TwoTick.lean#L56) and E for [CL-109](../../../../../PHASE_III/Phase3_0212/C109Feeder.lean#L188) and keep their final formulas in view. Fix arity \(P=b+2\). The two-tick rotation \(V=(a,\beta)\) satisfies \(a^2+\beta^2=1\). Set \((x_j,y_j)=V^j(1,0)\) and \(R_j=y_j^2\).

* `reference_left` identifies \(R_j\) with the protected left-register energy of the rotated reference \((1,-1)/\sqrt{2}\) after \(2j\) single ticks. This uses the binary feeder read \((x+y)^2/2\) on that reference. Preparing such a reference remains an experimental assumption.
* `signed_increment` uses the existing [midpoint identity](../../../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/ReferenceIncrementDraft.lean). `rational_value` uses the [even-tick rational trace](../../../../../PHASE_III/Phase3_0212/C109Main.lean#L37-L47) and [rational first coordinate](../../../../../PHASE_III/Phase3_0212/C109Trace.lean#L94) for \(x_j\) and \(R_j=1-x_j^2\). Thus `positive_spec` computes the positive part of \(d_j=R_{j+1}-R_j\) by a rational sign test. No real-order decision principle is required.
* `positive_bound` proves the quantitative bound below. `majorant_bound` proves it for any \(m_j\ge0\) satisfying \(d_j\le m_j\).

\[
 \sum_{j<2N}(d_j)_+\;\ge\;N a^2\beta^4 .
\]

For each fixed native arity, `rate_pos` uses [native outlet positivity](../../../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/NativeSamplingMomentDraft.lean) and the existing strictly positive rational square of \(\beta\). Given fixed gain \(g>0\) and finite budget \(B\), choose \(N\) with \(N>B/(g a^2\beta^4)\). The first \(2N\) increments demand more than \(B\). The existential statement in `finite_excess` is in Prop and gives a sufficient prefix, with no minimality or executable search claim.

## Proof checks

At the intermediate point \((x,y)=(x_{j+1},y_{j+1})\), put \(X=x^2-y^2\) and \(Y=2xy\). The previous and next second coordinates are \(ay-\beta x\) and \(ay+\beta x\). Using both unit identities gives

\[
 d_j^2+d_{j+1}^2
 = 2\beta^2(a^2Y^2+\beta^2X^2)
 = 2\beta^2\bigl(a^2\beta^2+(a^2Y)^2+(\beta^2X)^2\bigr).
\]

This proves `pair_bound`. For the summation, \(-1\le d_j\le1\) gives \(d_j(1+d_j)\le m_j(1+d_j)\le2m_j\). Move the old read to the right, sum in pairs and retain the terminal nonnegative read. This avoids a sign split in the lower-bound argument.

`no_budget` applies to every prefix-bounded payment ledger. `closed_return_excess` and `closed_return_no_payment` specialize to the [CL-159 round](../../../PAPER_F_CANDIDATES/2026-12-18-PHASE-BORN/loop/NativeClosedReturnDraft.lean). Its `clean` premise requires zero slot and all second-site inlet coefficients zero initially. The CL-160 estimate `orbit_ledger` in the same module bounds accumulated fresh squares by initial active energy since remaining active energy is a sum of squares. Even a different fixed round parameter cannot fund the entire schedule. The obstruction leaves recycled energy, replenishment, varying gains, renormalized samples and short windows open. It supplies no rule for exclusive outcomes or measured frequencies.

## Evidence and reproduction

Lean 4.35.0 on native source base `fcfa0ab`. The [replay](replay.py) recompiles seven [hash-bound draft dependencies](dependencies.sha256) and this draft in a fresh directory, then checks the [kernel replay](leanchecker.log), [12 public theorem outputs](endpoints.log) and [48 constants](axioms.tsv) including generated declarations. The reproduced inventory contains 17 without axioms, 7 with only `Quot.sound` and 24 with both `propext` and `Quot.sound`. The targeted run reused native compiled dependencies and built C109Main separately. It did not run the full publication gate.

From the repository root, build native imports if needed and run the checks.

```sh
dir=knowledge/reports/EF_D2_BRIDGE/2026-12-19/budget
python3 -I -B "$dir/replay.py" --build-imports
lake env python3 -I -B "$dir/replay.py"
python3 -I -B "$dir/control.py" | diff -u "$dir/control.log" -
```

The [independent rational recurrence](control.py) represents \(y=\beta t\) and updates \((x,t)\mapsto(ax-\beta^2 t,x+at)\). It checked 288 even prefixes across nine arities. At \(P=2\) the first three positive parts sum to \(29295/16384\). These [finite checks](control.log) exercise normalization and signs separately from the Lean proof.
