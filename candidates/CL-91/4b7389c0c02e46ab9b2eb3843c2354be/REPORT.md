## Statement and scope

CL-91 (Paper E, E-W2/E-W3/E-W4/E-W5/E-W6/E-W9, EW-C2), native QStar, Lean 4.35.0, claim base 307e81f6ecf9c1ad153dd097f32e441c84670978, author Claude. Object: the actual step `ffDRPParallelCountStep r a` (Phase3_0206): two independent native unit counts `ffDRPUnitCount (r.1+a.1)`, `ffDRPUnitCount (r.2+a.2)`. Notation: `cn = natCast`, residues `r`, increments `a`.

One step.
- `ff_ew_parallel_left_below` / `ff_ew_parallel_right_below` (draft): with `r.1+r.2 = 1`, `a.1+a.2 = 1` and the left (resp. right) sum in `(0,1)`, the step is `((0,1),(x,1-x))` (resp. `((1,0),(1-y,y))`).
- `ff_ew_parallel_exactly_one`: if `r.1+r.2 = 1`, `0 < r.1 < 1`, `a.1+a.2 = 1`, `0 ≤ a.1`, `0 ≤ a.2` and `r.1+a.1 ≠ 1`, then the counts are `(0,1)` or `(1,0)` and the new residues are complementary with `0 < r'.1 < 1`.
- `ff_ew_parallel_collision`: if `r.1+a.1 = 1` (same normalizations), the step is `((1,1),(0,0))`: both fire and the strict class is left.

Runs and ledger.
- `ffEWConstInputs x N` (N copies, `N : TreeN`), `ffEWParallelRun a N r` (N iterations of the actual step with accumulated counts).
- `ff_ew_run_left_train` / `ff_ew_run_right_train`: each counter of the run equals the native `ffDRPCountTrain` on its increments.
- `ff_ew_train_ledger`: for `x ≥ 0`, `0 ≤ r < 1`: `C(N) + r_N = r + N x`, `0 ≤ r_N < 1`, `C(N) < N x + 1` and `N x < C(N) + 1` (i.e. `|C(N) - N x| < 1`); `ff_ew_run_ledger` for both counters of the run (any nonnegative increments, no normalization needed).
- `ff_ew_train_period` / `ff_ew_run_period`: if `q x = cn m` (resp. `q a = (cn m, cn m')`), after `q` steps the counts are `m` (resp. `(m,m')`) and the residues return exactly to the seed. `q` is a period, not claimed minimal.

Grid invariance (indefinite exclusion of the collision).
- `ffEWGrid h e x := ∃ j, x = (cn j + h) e`. Hypotheses: `cn q · e = 1`, `0 < e`, `0 < h < 1`, `m ≤ q`, increments `(cn m · e, 1 - cn m · e)` (i.e. `w = m/q`, `0 ≤ m ≤ q`).
- `ff_ew_no_count_between`: `cn k + h ≠ cn q` for `0 < h < 1`.
- `ff_ew_grid_step`: from a complementary grid residue in `(0,1)` the step never collides, fires exactly one counter, keeps the residues complementary and strictly interior, and the new left residue is a grid point.
- `ff_ew_grid_run`: for every `N`, along the run: `C_L(N) + C_R(N) = N` (exactly one count per step), residues complementary, strictly interior, on the grid.
- `ff_ew_grid_seed_interior`: `j < q` gives `0 < (cn j + h) e < 1`; `ff_ew_grid_run_period`: with `q = m + m'` the grid run returns after `q` steps with counts `(m, m')`.
- Odd-numerator instance: `ff_ew_grid_odd_numerator` (`h + h = 1` gives `(cn j + h) e · (cn q + cn q) = cn (j+j) + 1`, i.e. `r = (2j+1)/(2q)`), `ff_ew_inverse_mesh` (`e = inv (cn q)` for `q > 0`), `ff_ew_half_facts` (native `ffDRPResidueHalf`), `ff_ew_odd_grid_run` (the registered instance `q > 0`, `m ≤ q`, `j < q`, all `N`).

Scope: a deterministic count law for supplied rational increments and a supplied seed class. Not a derivation of stochastic outcomes, of quantum rates, of the seed's formation, of the increments from response geometry, or of a physical click. At `w = 1/2` the word alternates, which is incompatible with independent fair outcomes.

## Reuse and dependencies

Single import `Phase3_0206.GenesisDRPResidualCoupling` (brings Phase3_0183 count bridge). Reused: `ffDRPParallelCountStep`, `ffDRPUnitCount`, `ff_drp_unit_count_calibrate`, `ffDRPCountTrain`, `ffDRPCountInputSum`, `ff_drp_count_train_balance` (ledger), `ff_drp_residue_rep_unique` (period), `ffDRPResidueHalf`, `eps_pos`, `eps_succ_add`; TOField order API, `TField.mul_inv_cancel`, `TOField.inv_pos`, `natCast_add/le/pos/nonneg/one`, `TreeN.le_or_lt/exists_of_le/succ_le_of_lt/add_succ`. No parallel arithmetic. Existing `ff_drp_residue_complementary_collision` covers the specific seed `(b,a)` with input `(a,b)`; `ff_ew_parallel_collision` is the general collision in the normalized setting. Existing synchronized/antisynchronized half-increment sequences (Phase3_0206) are the special case `q = 2`, `m = 1`. Duplicate search: no `ff_ew_*`, no constant-input count train, no grid invariant for the parallel step in production. Basis for the one-step part: ChatGPT staging draft `ComplementaryCounterDraft.lean` (blob 83242425), adopted verbatim apart from shared helpers.

## Derivation and countercheck

Exactly one: if `x = r.1+a.1 < 1` then `0 < x` and the right sum is `1 + (1-x) ∈ (1,2)`; if `x > 1` the right sum `2-x ∈ (0,1)` (positivity from `r.2 > 0`, `a.2 ≥ 0`). Ledger: telescoping is the existing count-train balance with input sum `cn N · x`; the bound follows from `0 ≤ r, r_N < 1`. Period: at `N = q` the balance reads `C + r_q = cn m + r` with both residues in `[0,1)`; uniqueness of the integer/residue decomposition gives `C = m`, `r_q = r`. Grid: the left sum is `(cn (j+m) + h) e`; it equals `1 = cn q · e` only if `cn (j+m) + h = cn q`, impossible since no count lies strictly between `cn k` and `cn k + 1`. If it exceeds `1`, then `q ≤ j+m`, `j+m = q + j'`, and the residue is `(cn j' + h) e`, again on the grid and `< 1` because the sum is `< 2`. Negative controls: dropping the off-collision hypothesis, weakening `0 < h` to `0 ≤ h` (then `h = 0` hits the lattice), and claiming count `succ m` in the period theorem are rejected. Independent exact recomputation earlier this day (Python fractions, CLAUDE_HOST_REPLAY.md): 5850 seed/weight cases `q ≤ 25`, 3q steps, 0 violations of exactly-one, ledger and period; 300 collision seeds exact.

## Primary sources

M. Morse, G. A. Hedlund, Symbolic Dynamics II. Sturmian Trajectories, Amer. J. Math. 62 (1940) 1–42, https://doi.org/10.2307/2371431 (metadata only; full text not inspected here). Rotation words and bounded discrepancy are classical; no novelty is claimed for the count law. The contribution is the native, constructive formalization on the actual DRP count step, with exact collision analysis. Neumaier & Stör, Entropy 28 (2026) 1265, https://doi.org/10.3390/e28111265 is cited by the Paper E draft for the stochastic-process requirement this deterministic law does not meet; not used in the proof.

## Implementation and build evidence

File `ComplementaryCounter.lean` (module `ComplementaryCounter`), namespace `LocalStar.Rootless`. Host commit 6ba7961. `lake build +Phase3_0206.GenesisDRPResidualCoupling` 24 jobs exit 0; isolated `lean -R <tmpdir> -o` exit 0, no warnings; `#print axioms` of all 25 public declarations: 13 `[propext, Quot.sound]`, 11 `[Quot.sound]`, `ffEWConstInputs` none (axioms.log). No Nat/Int/Rat/Fin, Mathlib, Classical.choice, native_decide or sorry; order decisions use the native decidable `TOField.lt_or_le`. No full build, lake check or export.

## Result and remaining obligations

Solved as registered: one-step exactly-one with preserved strict complementary residues, collision counterexample, odd-numerator grid invariance (proved for every half-shift `0 < h < 1`), ledger `|C_L(N) - N w| < 1`, q-step return with count `m`. No child obligation for CL-91. Open research outside CL-91 (per the Paper E report): realizing increments, seed and inter-layer gating from actual response geometry, and the hierarchical cascade bound.

## Integration and paper placement

Proposed placement: new module (e.g. `Phase3_0211.ComplementaryCounter`) importing Phase3_0206.GenesisDRPResidualCoupling, via an additive configuration migration. Catalogue: anchors for the 25 public declarations; Paper E chain E-W2–E-W6, E-W9. Purely mathematical count law conditional on supplied increments and seeds; no physical event or probability claim.
