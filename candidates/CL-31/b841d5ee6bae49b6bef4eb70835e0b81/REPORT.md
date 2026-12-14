## Statement and scope

CL-31 (P27), native, Lean 4.35.0, claim base 4c6608416ed03211b5a0e2a0b5a514e032639462, author Claude. Setting: the actual labelled Green/DtN pair of G741 for an anchor label `a` and a duplicate-free list `R` of nonanchor labels (`L = a :: R`, `a ∉ R`, injective labelling `f`), `r = |R|`, `Dd` a depth bound for the terminals.

Abstract finite-list layer (any index type, any duplicate-free `R`):
- `c31_inverse_difference`: if `D G = I` and `Ghat M = I` on `R` (as sums over `R`), then `Ghat - G = Ghat (D - M) G` entrywise on `R`.
- `c31_perturbation_half`: if moreover `0 <= G <= Dd` and `|D - M| <= eps` entrywise, and `a (2 Dd + 1) < 1` with `a = r^2 Dd eps`, then `2 |Ghat - G| < 1` entrywise. No series and no new inverse construction: the bound uses the finite maximum `c31Max` and the fixed-point inequality `x <= a (Dd + x)`.
- `c31_round_unique`: two counts within distance `1/2` of the same value coincide.

Actual layer:
- `c31_actual_left_inverse`, `c31_actual_right_inverse`: the actual reduced Green/DtN pair satisfies `G D = I` and `D G = I` on `R` (anchor row/column removed using `r190Green_anchor_zero`, symmetries).
- `c31_green_le_distance`: Green entries (common anchor edge counts) are at most the anchor distance of the second terminal.
- `c31_actual_noisy_recovery`: for any supplied left inverse `Ghat` of a noisy matrix `M` with `|D - M| <= eps` entrywise and `r^2 Dd eps (2 Dd + 1) < 1`, every entry of `Ghat` is within `1/2` of the actual common anchor edge count, which is the unique count with this property (nearest-integer recovery).
- `c31_actual_models_coincide`: two admissible models `f`, `g` (depths at most `Dd`) whose reduced DtN entries differ by at most `eta` with `r^2 Dd^2 eta < 1` have identical common anchor edge counts on `R` and identical labelled DtN matrices on `a :: R` (hence, by `r197DtN_common_labelled_hull`, the same labelled hull data).

Scope: unit primitive edges, supplied depth bound and entrywise bounded noise; a sufficient threshold, not an optimal one. Existence of the noisy inverse is a premise (supplied `Ghat`), as the obligation requires ("no new inverse construction"). Not a weighted-tree or continuum result.

## Reuse and dependencies

Single import `Rootless_Global.G741LabelledDtNReconstruction`. Reused: `r197LabelGreen`, `r197LabelDtN`, `r197LabelGreen_action`, `r197LabelDtN_symm`, `r197Green_agreement_DtN`, `r190Green_common_edge_count`, `r190Green_anchor_zero`, `r190CommonAnchorEdges_diagonal`, `omegaGreenUnitColumn_symmetric_unconditional`, `omegaGreenUnitColumn_self_zero`, `countP`, `memB_true`, the `sumL` API (`sumL_swap`, `sumL_mul_pt`, `sumL_le`, ...), TOField `abs` laws and TreeN order. Two tiny private list lemmas (`c31_abs_sumL`, `c31_sumL_const`) duplicate statements available elsewhere (`LocalStar.abs_sumL_le` in GreenIdentify) that are not in this import closure; importing GreenIdentify only for a three-line induction was judged worse. `c31Max` is new: no finite maximum over a list for ordered fields was found in the source. Basis: P27 record and its analytic note; the Neumann-series argument there is replaced by the series-free fixed-point bound.

## Derivation and countercheck

Identity: `Ghat (D G) = Ghat` and `(Ghat M) G = G`, subtract and exchange the finite sums. Bound: each entry of `Ghat (D - M) G` is at most `sum_v |Ghat(s,v)| * r eps Dd`; with `|Ghat(s,v)| <= G(s,v) + |Ghat - G| <= Dd + x`, `x` the finite maximum of `|Ghat - G|`, this gives `x <= a(Dd + x)`, so `(1 - a) x <= a Dd` and `2 (1 - a) x <= 2 a Dd < 1 - a` when `a(2 Dd + 1) < 1`; dividing by `1 - a > 0` gives `2x < 1`. Stability: with `Ghat = G_f`, `M = D_f`, `D = D_g`, `G = G_g` the same identity gives `|G_f - G_g| <= r^2 Dd^2 eta < 1` between integers. Negative controls: the bound with `(Dd + 1)` in place of `(2 Dd + 1)`, and the reversed distance inequality, are rejected. Independent numeric control (own numpy code): 400 random unit-edge trees, 2000 noisy reduced DtN inversions below the threshold, 0 rounding failures, max observed error 0.4924 (< 1/2, so the threshold is not far from tight in some instances).

## Primary sources

H. Gernandt, J. Rohleder, A Calderon type inverse problem for tree graphs, Linear Algebra Appl. (2022), arXiv:2002.03670 (abstract checked: DtN matrix at one energy determines leaf distances and the weighted tree). Exact recovery is classical; the contribution here is the native quantitative noise threshold and integer rounding on the actual Omega carrier. No novelty claim for perturbation of inverses.

## Implementation and build evidence

File `DtNPerturbation.lean` (module `DtNPerturbation`), namespace `LocalStar.Rootless`. See build.log: targeted build 319 jobs exit 0, isolated `lean -o` exit 0 with no warnings, 12 declarations with axioms [propext, Quot.sound] (5) or [Quot.sound] (7). No Nat/Int/Rat/Fin, Mathlib, Classical.choice, native_decide or sorry.

## Result and remaining obligations

Solved as registered (perturbation and integer recovery under the stated depth/noise bound, plus the two-model stability statement). No child obligation.

## Integration and paper placement

Proposed placement: new module (e.g. `Phase3_0212.DtNPerturbation`) importing G741, via an additive configuration migration. Catalogue: anchors for the 12 declarations, link to P27. Purely mathematical.
