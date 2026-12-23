# A three-input test of an active H12 receiver

The seven Lean modules use the namespace `CNNA.PaperEUnit.Detector`. Their main result is `signed_bound`. A fixed positive quadratic readout after a single pairing-preserving coupling makes a definite prediction for three input fields. The actual H12 receiver violates this prediction, even when the coupling may consume the entire input and use an arbitrarily large common reservoir.

## Live inputs and the actual output

Fix any live `Setup p`, one of its two receiver arms `i`, and write \(d=\texttt{distance r i}\), \(P=\texttt{PaperEActivation.price}>0\). The tap charge is \(2a^2\), whereas the stored cell's lamp is normalized to one. These are distinct scales. The explicit witness in `probe_dose` is

\[
   a=\sqrt{\tfrac12\,(3P/4)},\qquad 2a^2=3P/4.
\]

The two successive source samples are \(a,ta\) along the travelling mode for arm \(i\). All later source samples and the other input mode vanish. The first captured state is identical for all \(t\). Write \(x(t)\) for the actual field just after the second injection, before its capture. In Lean this is `incoming r i t`, formed by `inject` on the first `caught` state. In particular it includes any first deposit already captured when \(d=0\). The identities `affine` and `reflected` certify the two midpoints used below.

The output \(L_n(t)\) is the lamp of the second arrival slot at age \(n\) in `observe` after exactly \(d+2+n\) receiver steps with that many ready cells per arm. The live feed, both arms, transport, capture, bank, recontact and ready supply are those of Review 14. For a fixed age all three runs have the same supply and duration. Increasing the age permits a larger finite supply. The proof uses `actual_receiver`, `flown`, `counted_step`, `warmup` and the H12 slot retention theorem.

| Second amplitude multiplier | First charge | Second charge | Bank at second arrival | New lamp for \(K>0\) |
|---|---:|---:|---:|---:|
| \(-1/2\) | \(3P/4\) | \(3P/16\) | \(15P/16\) | 0 |
| \(+1/2\) | \(3P/4\) | \(3P/16\) | \(15P/16\) | 0 |
| \(+1\) | \(3P/4\) | \(3P/4\) | \(3P/2\) | \(h(KP/2)>0\) |

Here \(h(z)=r(2-r)\) with \(r=\min(1,\max(0,z))\). The first deposit leaves every preceding cell ready. Consequently the second contact sees the true bank minus \(P\). The two dark slots stay dark at every age. The bright slot is fully lit from contact if \(KP\ge 2\). For every \(K>0\) and \(\kappa>1\), it is fully lit from some finite age onward. The latter statement uses the existing regeneration theorem. The table concerns the indicated slot only.

## Candidate realization and quantitative obstruction

Allow any three completion spaces and any map \(U\) satisfying `Joint` for all input fields and auxiliary states,

\[
   \langle U(x,w), U(x',w')\rangle
       =\langle x,x'\rangle+\langle w,w'\rangle.
\]

Fix the same \(w\) across the three tests. It can include arbitrary ready states, a clock, previous detector data and an additional reservoir of any norm. The proof requires neither a surviving copy of the input nor a fixed output phase. Preservation of the pairings forces both input midpoint relations to persist, by evaluating the squared norm of the midpoint defect. The common reservoir term cancels.

For any biadditive form \(e\) nonnegative on the diagonal, let \(y(t)=e(U(x(t),w),U(x(t),w))\). This includes any fixed positive operator effect in this representation and, by `region_positive`, projected energy. No upper bound or symmetry of the form is needed. The two midpoint identities imply

\[
     y(1)+3y(0)=3y(1/2)+y(-1/2).
\]

The value at zero is only an auxiliary nonnegative term. **Three** comparisons suffice. If the two dark responses are at most \(\varepsilon\) and \(L_n(1)\le y(1)+\varepsilon\), then

\[
     L_n(1)\le 5\varepsilon.
\]

Thus exact reproduction already fails at first contact for any positive gain. For \(KP\ge 2\) one has \(1\le5\varepsilon\) at every age. For \(K>0,\ \kappa>1\) there exists a finite age after which this holds for every candidate map, common reservoir and positive form. They may even be chosen anew for each age. The bound is in normalized lamp units.

A complementary test uses only nonnegative multipliers \(0,1/2,1\) and a fixed output projection. In that case the projected amplitudes satisfy \(\sqrt{y(1)}\le 2\sqrt{y(1/2)}+\sqrt{y(0)}\), giving \(L_n(1)\le10\varepsilon\). This test requires no phase reversal.

## Scope and reproducibility

These are calibration challenges at the live receiver interface. Membership of the three feeds in a particular autonomous source orbit has not been proved. A source restricted to a smaller input family, preparation-dependent auxiliary states, nonlinear readout, or a different encoding such as a normalized tensor-product preparation requires a separate analysis. The proof concerns deterministic lamp values in the stated representation. It gives no general obstruction to quantum measurements or stochastic click models.

Compile in this order on the Review 14 paths with Lean 4.35.0 and warnings as errors.

| Module | Key statements |
|---|---|
| `Unit15DGram` | `mid_output`, `shared`, `mid_amplitude`, `error_floor` |
| `Unit15DDose` | `probe_dose`, `half_second`, `full_second`, `discharge` |
| `Unit15DInput` | `same_prefix`, `affine`, `first_bank`, `second_bank` |
| `Unit15DCell` | `prefix_dark`, `second_slot`, `both_dark`, `at_contact`, `immediate`, `eventually` |
| `Unit15DSwitch` | `Joint`, `no_exact_contact`, `uniform_now`, `uniform_after` |
| `Unit15DPositive` | `test_identity`, `region_positive`, `half_reverse`, `reflected` |
| `Unit15DSigned` | `signed_identity`, `signed_bound`, `signed_no_contact`, `signed_immediate`, `signed_after` |

The direct dependencies outside these modules are `Det14Replay`, `Det14Margin` and `ConsolidatedR85.HaarEnergyNorm`. No Mathlib import is used.

## Sharpness

[Unit15Sharp](Unit15Sharp.lean) tests the two dark samples and the saturated third sample. The theorem `signal_in` recovers the actual input coordinate $ta$ via the live `launch_equal` theorem, also for zero path length. The probe has positive dose. Its inverse is obtained from the positive dose, without a test for equality on arbitrary amplitudes. Take the positive form $e(x,x')=4s_i(x)s_i(x')/(5a^2)$ where $s_i$ is the selected origin coordinate. Then `sharp` gives responses $1/5,1/5,4/5$. This attains the lower bound among positive quadratic observations on the input itself. The test allows unrestricted norm. It does not construct a normalized effect on an output register, nor a stored event. The sharpness statement applies to this calibration triple. It does not assert sharpness for a class imposing additional constraints.
