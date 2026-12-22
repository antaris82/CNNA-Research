# Delayed real readout after removal of a prepared prefix

## Scope and dependencies

This is a partial result for CR-chatgpt-03c95fa560124b98bd1ca98438c00f83. The Lean module imports only `Preparation` and uses `CNNA.PreparedAnalyzer`. The two preparations are the native source rays from `MemoryGeometry.ray`. The hypothesis $(1+r)t = 1$ uses $r=a^2$ for $a$ equal to `cl104A b`. The native interval theorem gives $0<r<1$. Both feedback rules are included, with `weak=false` denoting repeated order and `weak=true` alternating order. The proof uses the actual `MemoryLaw.drive`, `PairedRadiation.atOut`, and the imported definitions of `RealAnalyzer.area`, `RealAnalyzer.energy` and `RealAnalyzer.selfPower` on a single real state.

Here $m$ counts the prefix pulses removed by `SourcePreparation.residual`. The case $m=1$ removes the first packet. The case $m=0$ gives the uncut ray. A ray can also come from the bank membership and first-read hypotheses via `SourcePreparation.recognized_iff`. That membership is an external restriction. This module analyzes the residual in the initial representation. PreparationChain.actual_body and native_interior provide the transfer to the interacting register for m=1.

## Exact windows and discrimination

Write $X_d(n)$ for pulse number $n$, starting with $n=0$. The sample has two real coordinates. For the other source the two coordinates are exchanged. Going forward one pulse multiplies them by $r$, with an exchange precisely under alternating feedback. For any $z=X_d(n)=(x,y)$, `pulse_gap` proves that $D(z)=x^2-y^2$ is nonzero. Its proof uses the wedge identity and nonvanishing native scale rather than inferring unequal squares from unequal amplitudes. Write $R(z)=x^2+y^2$.

- At time $k+m+2$ the residual's cells $k,k+1,k+2$ contain $X_d(m+1),X_d(m),0$, by `retained`. The area of the first two cells vanishes exactly for repeated order by `area_zero_iff`. The proof bridges to `FeedbackLaw.detect` via `MemoryLaw.observed`.
- At time $k+n+3$, for every $n\ge m$, the same three cells contain $X_d(n+2),X_d(n+1),X_d(n)$ by `interior_retained`. All three pulses are nonzero. The result holds at arbitrary propagation depth $k$. Increasing $n$ selects later freshly generated pulses.
- Fix the two real taps $u=(1,0)$, $v=(0,1)$. The resulting trace at each cell is its first amplitude plus its older neighbor's second amplitude. All differences below use the order false preparation minus true preparation.

At the first window, let $z=X_{\rm false}(m)$. The difference of `RealAnalyzer.energy` values is $F(q)D(z)$, where $F(q)=r(r-2q)$ for repeated order and $F(q)=-r(r+2)$ for alternating order. Thus the exact blind set is repeated order with $q+q=r$ by `power_equal_iff`. In particular $q=0$ separates in both cases. This result is independent of the spin-packet criterion in `RealAnalyzer.real_criterion`, which concerns a different signal class.

The native `RealAnalyzer.selfPower` functional uses adjacent observed amplitudes in its own calibration and has no $q$ argument. At this first window the difference is $R(z)F(r)D(z)$ by `self_difference`. It never vanishes by `self_separates`. The equality concerns differences between the preparations. It does not assert an effective $q=r$ separately for each alternating branch.

At the fully populated window set $z=X_{\rm false}(n)$. The difference of `selfPower` values is $R(z)r^2 B(r)(r^2-1)D(z)$, with $B(r)=1-r^2$ in the repeated case and $B(r)=(1+r)^2$ in the alternating case. The exact factors come from `inside_difference` and `interior_measured`. All are nonzero, proving `interior_separates`. In particular, even a zero oriented area under repeated feedback does not obstruct these measurements. Separation survives removal of the adjacent zero cell as a possible distinguishing feature.

## Checks and boundaries

Lean 4.35.0 was run against the existing native dependency cache and compiled `Preparation`. Reproduction with those modules on LEAN_PATH, including the current directory, uses the following commands.

    lean -j2 -DwarningAsError=true -o PreparedAnalyzer.olean PreparedAnalyzer.lean
    leanchecker -v PreparedAnalyzer
    # The joint replay invokes Print.lean for all seven modules.
    python3 -E -s -B crosscheck.py

Targeted compilation and replay passed. All 21 public theorem audits report only `propext` and `Quot.sound`. The polynomial identities use `PolyId.polyCheck_sound` with kernel reduction. The local exact-rational countercheck evaluates the coordinate recurrence and the original readout functions on three rational unit-circle pairs. It passed 144 first-window cases, including all 12 expected equal-energy cases, and 96 fully populated windows. These rational examples test the algebra. They are not assumed to be reachable values of `cl104A`. No fresh full library build or role-independent review was performed here.

The analyzer rows are fixed by design. Their dynamical selection, a robust finite-resolution lower margin, event semantics and a physical realization remain open. The nonzero differences are pointwise in finite $n$. The geometric pulse amplitudes make uniform late-time discrimination with fixed noise tolerance a separate question. The name `selfPower` denotes the existing polynomial functional. This proof asserts discrimination and makes no additional positivity or detector interpretation claim.
