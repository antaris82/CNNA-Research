## Statement and scope

CL-34 (P30), native, Lean 4.35.0, claim base 8f938e76676e3b38818eb8bb9cd6e31850ae0dfa, author Claude. Setting: G727's critical shell moment `M_k = r187CriticalShellMoment q k` (kernel magnitude at common depth `k` times distance weight `W_k = q^-k` times shell mass `(q-1) q^-(k+1)` in the uniform q-boundary sector measure), `q >= 2` written as `1 < natCast q`, `Q = natCast q`.

- `c34ShellSum q N` (= `S_N = Σ_{k<N} M_k`), `c34_scaledSum_eq`: G727's `r187CriticalShellScaledSum q N = (Q+1) Q S_N`.
- `c34_shell_sum_exact` (cleared closed form with exact remainder): `(Q+1)^2 Q S_N + Q^2 (Q-1) W_N^2 = N (Q+1)(Q-1)^2 Q + Q^2 (Q-1)`, all `N` including `N = 0`.
- `c34_shell_sum_closed`: `S_N = N (Q-1)^2/(Q+1) + Q(Q-1)/(Q+1)^2 (1 - W_N^2)`, the record formula with `W_N^2 = q^-2N`.
- Per-shell bounds: `c34_moment_upper` (`Q M_k <= (Q-1)^2`, attained at `k = 0`), `c34_moment_lower` (`(Q-1)^2 <= (Q+1) M_k`), `c34_moment_nonneg`, plus `c34_weight_le_one`, `c34_weight_succ_lt_one`.
- Moment threshold with geometric weight `r >= 0` (`c34WeightedSum q r N = Σ_{k<N} r^k M_k`; for real order `alpha` one has `r = q^-(alpha-1)`):
  - `c34_weighted_upper`: `0 <= r <= 1` gives `(1-r) Q Σ_{k<N} r^k M_k <= (Q-1)^2` for all `N`;
  - `c34_weighted_bounded`: `0 <= r < 1` gives the uniform bound `(Q-1)^2 / ((1-r) Q)`;
  - `c34_weighted_lower`: `1 <= r` gives `N (Q-1)^2 <= (Q+1) Σ_{k<N} r^k M_k`;
  - `c34_weighted_unbounded`: `1 <= r` gives partial sums above every bound, with explicit `N = archBound((Q+1) C / (Q-1)^2) + 1`;
  - `c34_weighted_threshold`: for `0 <= r`, bounded partial sums iff `r < 1`;
  - integer orders: `c34_integer_alpha_above` (`alpha = m+2`, `r = q^-(m+1)`, finite) and `c34_integer_alpha_below` (`alpha = 1 - j`, `r = q^j`, including the critical `alpha = 1`, infinite).
- Generic tools: `c34Sum`, `c34Pow`, `c34_sum_mul_left`, `c34_telescope`, `c34_geometric`, `c34_pow_nonneg`, `c34_one_le_pow`.

Scope: "finite moment" means uniformly bounded partial sums of nonnegative terms (monotone), stated natively; the real-exponent dictionary `r = q^-(alpha-1)`, and `r < 1 <-> alpha > 1` for real `alpha`, stays outside Lean, as in the record (native real powers are not available). Jump-intensity moment at the fixed point, no time-displacement moment, no Markov process derivation.

## Reuse and dependencies

Single import `Rootless_Global.G727HaarCriticalJumpMoment`. Reused: `r187CriticalShellMoment`, `r187CriticalShell_scaled`, `r187CriticalShell_scaled_lower`, `r187CriticalShellScaledSum`, `omegaSectorCylinderWeight` with `_step`, `_pos`, `_nonneg`, `inv_one`, `le_archBound`, the TOField/CRing API. No existing finite telescoping, geometric-sum or general power API over QStar was found in the import closure, so `c34Sum`, `c34Pow`, `c34_telescope`, `c34_geometric` are new and small. Three private order helpers (cancellation of a positive left factor, strict versions) are local because the foundation lists only the non-strict monotone direction for ordered fields. `r164PrefixContribution_step_cert` shows a reflective `polyCheck` exists; it was not needed because the one polynomial step is factored by hand (`c34_step_balance` with `(Q+1)(Q-1)+1 = Q^2`).

## Derivation and countercheck

Exact sum: with `f k = (Q+1)^2 Q M_k = (Q+1)(Q-1)^2(Q+W_k^2)` (G727) and `g k = Q^2(Q-1) W_k^2`, one shell balances as `f k + g(k+1) = (Q+1)(Q-1)^2 Q + g k`, because `W_k = Q W_{k+1}` and `(Q+1)(Q-1)+1 = Q^2`; telescoping and `W_0 = 1` give the identity, and dividing by `Q(Q+1)^2` gives the closed form. Threshold: `Q M_k <= (Q-1)^2` from `W_k <= 1`, geometric telescoping `(1-r) Σ r^k + r^N = 1`; for `r >= 1`, `r^k >= 1`, `M_k >= 0` and `(Q+1) M_k >= (Q-1)^2` give linear growth, and `(Q-1)^2 > 0` with the explicit Archimedean bound gives unboundedness. Negative controls: the bounded statement at `r <= 1` and the exact sum with remainder constant `q(q-1)` are both rejected. Independent exact control from the raw definitions (Python Fractions): 2576 checks, 0 failures; the upper bound is attained (`q M_0 = (q-1)^2`).

## Primary sources

A. Bendikov, A. Grigor'yan, Ch. Pittet, W. Woess, Isotropic Markov semigroups on ultra-metric spaces, Russian Math. Surveys (2014), arXiv:1304.6271; J. Kigami, Dirichlet forms and associated heat kernels on the Cantor set induced by random walks on trees, Adv. Math. (2010). Context only, as already recorded for P30 (ultrametric jump kernels and moment criteria); the exact coefficients here are not taken from them. No novelty claim for geometric-series thresholds.

## Implementation and build evidence

File `CriticalShellMoment.lean`, namespace `LocalStar.Rootless`, see build.log: targeted G727 build 495 jobs exit 0; candidate compile exit 0 with 0 warnings; isolated `lean -R -o` exit 0; 25 public declarations, axioms [Quot.sound] (13) or [propext, Quot.sound] (12). No Nat/Int/Rat/Fin, Mathlib, Classical.choice, native_decide or sorry.

## Result and remaining obligations

CL-34 solved as registered: summation of the critical shell identity, exact remainder, and the higher/lower moment threshold in the classical sector measure (with the real-exponent dictionary stated outside Lean, as in the record). No child obligation.

## Integration and paper placement

Proposed placement: new module (e.g. `Phase3_0212.CriticalShellMoment`, next to CL-31's `Phase3_0212.DtNPerturbation`) importing G727, via an additive configuration migration. Catalogue: anchors for the 25 public declarations, link to P30 (JUMP_FORM). Purely mathematical.
