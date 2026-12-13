module

public import LocalStar.BarycentricChoiceCodes
public import LocalStar.BarycentricCompletion
public import LocalStar.BarycentricFlowFinite
public import LocalStar.BarycentricInfiniteSupport
public import LocalStar.BarycentricRealCoordinates
public import LocalStar.BarycentricRealFlow

@[expose] public section

/-!
# Task 32A — truncations of a tail-controlled rational flow as Cauchy data

The limited connection to the completion (Task 32A, §7).  For a rational edge flow `F : RatFlow b`
with a **supplied** tail modulus `μ` (`RatTailMod F μ`: beyond depth `μ k`, every finite deeper shell
carries flow at most `eps k`), the exact truncation distance `trunc_dist` makes the sequence of
finite truncations `n ↦ truncPt F n` modulated Cauchy data of the Task 31 completion, with modulus
`μ` itself.  Everything is an explicit construction: the tail modulus is data, no selection principle
is used.

* `truncCSeq F μ h : BaryCSeq b` and its completion point `ratFlowPoint F μ h : BaryComplete b`;
* `ratFlowPoint_mod_indep` — the point does not depend on the supplied modulus;
* `trunc_converges` — the embedded truncation at depth `n ≥ μ k` is `eps k`-close to the point;
* `ratFlowPoint_of_finite` — for a flow vanishing beyond depth `N` (modulus `fun _ => N`), the point
  is the embedded rational truncation `truncPt F N`;
* `ratFlowPoint_flowOfPt` — every rational barycentric point is recovered from its own flow.

**Task 32B additions** (coordinate recovery, necessary flow conditions, coordinate uniqueness; the
coordinate interface `coordC` now lives in `LocalStar.BarycentricCompletion`):

* B1 `coordC_ratFlowPoint` — `coordC (ratFlowPoint F μ h) e = ofQ (F.fn e)`; with
  `coordC_ratFlowPoint_mod_indep`, `coordC_ratFlowPoint_root`, `coordC_ratFlowPoint_flowOfPt`,
  `coordC_geoPoint`, `coordC_geoPoint_chain`;
* B2 `coordC_root_sum_le`, `coordC_child_sum_le` (summed outgoing-flow inequalities over
  `Child.enum b`, real finite sums `sumRL`), `vertexDefect`, `vertexDefect_nonneg`,
  `vertexDefect_embed`;
* finite `L¹` domination `sum_abs_coordC_le` (duplicate-free lists), `sum_coordC_le_add`;
* tail control `tail_control` / `tail_control'` (proposition level), `CoordTailMod`,
  `coordTailMod_of_reps` (tracked modulus from specified rational representatives),
  `coordTailMod_ratFlowPoint`;
* `coordDistN` with U1 `coordDistN_le`, U2 `completedDist_le_coordDistN`, U3 `coordC_injective`,
  `coordC_eq_iff`, U4 `realizeE_injective`, `realize_eq_iff_eqv`;
* rational-flow corollaries `RatFlow.ext_fn`, `ratFlowPoint_eq_of_fn`, `fn_eq_of_ratFlowPoint_eq`,
  `ratFlowPoint_eq_iff`;
* regression controls in `Task32BTests` (kept here: a module importing this one would exceed the
  import-depth budget).

**Task 32C additions** (§1–§11, controls in `Task32CTests`):

* `flowOfC` (every completion point determines an independent `RealFlow`), `realTailCond_coordC`,
  `realTailMod_coordC_iff`, `weightR_coordC`; `RatFlow.toRealFlow`, `realTailMod_of_ratTailMod`;
* `approxErr`, `TrackedRealApprox` (uniform finite-coordinate approximation on every duplicate-free
  edge list); C1 `tracked_bdistE_le`, `trackedCSeq`; C2 `reconstructTracked`,
  `coordC_reconstructTracked`, `reconstructTracked_indep`, `reconstructTracked_reindex`;
  C3 `tracked_exists_of_point`, `coordC_image_iff`, `tracked_exists_unique`;
  `reconstructTracked_ratFlow`, `tracked_ratFlow`;
* `BaryChoice` (explicit hypothesis), `realFlow_surj_of_choice`, `realFlow_image_iff_tail_of_choice`;
* `realFlowOfPtR`, `weightR_realFlowOfPtR`, `embedR_of_choice`, `embedR_of_tracked`;
* `tracked_const`, the ray flow `rayFlow` with `not_realTailCond_rayFlow`, `rayFlow_not_point`.

**Task 32D additions** (`BaryChoice` itself now lives, unchanged, in `BarycentricChoiceCodes`):

* route A: `realFlow_surj_of_choiceNN`, `realFlow_image_iff_tail_of_choiceNN`,
  `realFlow_exists_unique_of_choiceNN`, `tracked_exists_of_choiceNN`, `embedR_of_choiceNN`;
* route B: `repTracked`, `trackedRealApprox_rep`, `reconstructRep`, `coordC_reconstructRep`,
  `reconstructRep_unique`, `reconstructRep_indep`, `realFlow_point_of_rep`, `ratFlowRep`,
  `reconstructRep_ratFlow`, `realize_beyond_zero`;
* comparison: `tailMod_of_choiceNN`, `realFlow_point_of_nonempty_rep`,
  `realFlow_point_of_rep_choiceNN`, `realFlowRep_of_lifting`, `realFlow_surj_of_lifting_choiceNN`;
* regression controls in `Task32DTests`.

**Task 32E additions** (isometric characterization; the low-level carrier `SummableRealFlow`,
`FlowDistN` and `FlowL1Distance` live in `BarycentricRealFlow`, so no module exceeds the import-depth
budget):

* §A `toSummableFlow` with `toSummableFlow_fn`, `toSummableFlow_val`, `toSummableFlow_tail`,
  `toSummableFlow_injective`, `toSummableFlow_eq_iff`, `toSummableFlow_zero_arity`,
  `baryComplete_zero_arity_eq`, `toSummableFlow_embed`, `toSummableFlow_ratFlowPoint`;
* §B `flowDistN_coordC` (D6); §C `completedDist_flowL1` (M7), `flowL1Distance_coordC_iff` (M8),
  `toSummableFlow_flowL1`, `toSummableFlow_flowL1_iff`, `flowL1Distance_embed`,
  `completedDist_eq_zero_iff_flow`;
* §D (explicit hypothesis `ChoiceNN`) `toSummableFlow_surj_of_choiceNN`,
  `toSummableFlow_bijective_of_choiceNN`, `summableFlow_dist_exists_unique_of_choiceNN`,
  `summableFlow_dist_iff_of_choiceNN`, `isometric_characterization_of_choiceNN`;
* §E (choice-free, represented flows) `toSummableFlow_reconstructRep`, `reconstructRep_flowL1`,
  `reconstructRep_flowL1_iff`, `reconstructRep_flowL1_point`;
* §F the tracked carrier `TrackedSummableFlow` with the explicit metric function `trackedFlowDist`
  and its metric laws;
* regression controls in `Task32ETests`.

**Task 33 additions:**

* zero-arity control: `completion_zero_arity_locallyCompact` (the one-point completion at `b = 0`
  is locally compact), `completion_zero_arity_not_nowhere` (the global negative theorem fails at
  `b = 0`, and `Child 0` is empty);
* `trackedFlowDist_pseudometric` (a pseudometric on the raw tracked carrier), the extensional
  quotient `TrackedFlowQ` with `trackedFlowQDist` and its separation law
  `trackedFlowQDist_eq_zero_iff`, `trackedFlowQDist_metric`;
* regression controls in `Task33ZeroArityTests`.

Task 34 (§A, §A4, §H):
* A1–A3 `TrackedApproxData` (coordinates, an explicit rational approximation sequence, a proof of
  `TrackedRealApprox`), its extensional quotient `TrackedApproxQ` (equality of coordinate functions),
  `TrackedApproxQ.toPoint` (descent of `reconstructTracked`), `toPoint_injective`,
  `toPoint_surjective` (Prop-level, from `tracked_exists_of_point`, no `ChoiceNN`),
  `toPoint_bijective`, the descent inverse `TrackedApproxQ.ofPoint`, the transported metric
  `trackedApproxQDist` (`trackedApproxQDist_metric`) and its `FlowL1Distance` characterisation;
* A4 `TrackedFlowQ.toPoint` (isometric, injective), `TrackedFlowQ.toApproxQ`, the exact range
  criterion `TrackedFlowQ.mem_range_iff` and surjectivity criterion `toPoint_surjective_iff`
  (surjective iff the data principle `TrackedFlowData b`), `trackedFlowData_of_lifting_choiceNN`;
* H `TrackedSummableFlow.ofRat`, `trackedFlowQ_range_embedded` (every embedded rational point is in
  the range, choice-free), `trackedFlowData_zero` (the data principle at arity `0`),
  `trackedFlowQ_range_dense` (the range meets every nonempty open set);
* controls in `Task34ATests`.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ)
open Word (depth)

namespace LocalStar

namespace SComplex

open FTree Ground

variable {b : TreeN}

/-- **The truncations of a tail-controlled rational flow, as modulated Cauchy data.** -/
def truncCSeq (F : RatFlow b) (μ : TreeN → TreeN) (h : RatTailMod F μ) : BaryCSeq b where
  seq := fun n => BaryPtE.mk (truncPt F n)
  mod := μ
  isMod := fun k m n hm hn => trunc_cauchy F h k m n hm hn

/-- **The completion point of a tail-controlled rational flow.** -/
def ratFlowPoint (F : RatFlow b) (μ : TreeN → TreeN) (h : RatTailMod F μ) : BaryComplete b :=
  BaryComplete.mk (truncCSeq F μ h)

/-- The point does not depend on the supplied tail modulus. -/
theorem ratFlowPoint_mod_indep (F : RatFlow b) {μ ν : TreeN → TreeN} (hμ : RatTailMod F μ)
    (hν : RatTailMod F ν) : ratFlowPoint F μ hμ = ratFlowPoint F ν hν :=
  mk_eq_of_seq_eq fun _ => rfl

/-- **The embedded truncations converge to the point**, with the supplied modulus. -/
theorem trunc_converges (F : RatFlow b) {μ : TreeN → TreeN} (h : RatTailMod F μ) {k n : TreeN}
    (hn : PathLE (μ k) n) :
    completedDist (embedBary (BaryPtE.mk (truncPt F n))) (ratFlowPoint F μ h) ≤ TreeR.ofQ (eps k) :=
  dist_embed_seq_le (truncCSeq F μ h) hn

/-- A flow vanishing beyond depth `N` has the constant tail modulus `fun _ => N`. -/
theorem ratTailMod_of_finite (F : RatFlow b) {N : TreeN} (hF : ∀ e, PathLT N (depth e) → F.fn e = 𝟘) :
    RatTailMod F (fun _ => N) := fun k M j hM => by
  rw [sumL_eq_zero fun e he =>
    hF e (TreeN.lt_of_le_of_lt hM ((mem_shellL M j).mp he).1)]
  exact eps_nonneg k

/-- **A finitely supported flow gives the embedded rational truncation.** -/
theorem ratFlowPoint_of_finite (F : RatFlow b) {N : TreeN} (hF : ∀ e, PathLT N (depth e) → F.fn e = 𝟘) :
    ratFlowPoint F (fun _ => N) (ratTailMod_of_finite F hF) = embedBary (BaryPtE.mk (truncPt F N)) :=
  mk_sound fun k => ⟨N, fun n hn => by
    show bdist (truncPt F n) (truncPt F N) ≤ eps k
    rw [bdist_symm, trunc_stable_of_finite F hF hn]
    exact eps_nonneg k⟩

/-- **Every rational barycentric point is recovered from its own flow**: with `N` bounding the
support depth, the completion point of the flow of `p` is the embedded point `p`. -/
theorem ratFlowPoint_flowOfPt (p : BaryPt b) {N : TreeN}
    (hN : ∀ u, PathLT N (depth u) → p.coef.fn u = 𝟘) :
    ratFlowPoint (flowOfPt p) (fun _ => N)
        (ratTailMod_of_finite (flowOfPt p) (fun _ he => realize_deep_of_supp p hN he)) =
      embedBary (BaryPtE.mk p) := by
  rw [ratFlowPoint_of_finite (flowOfPt p) (fun _ he => realize_deep_of_supp p hN he)]
  exact embed_mk_eqv (trunc_flowOfPt p hN)

/-! ## Example: a rational flow with infinite but summable support -/

/-- **The geometric completion point** (`b ≥ 1`, witnessed child `c`): the completion point of the
geometric ray flow `geoFlow c` (`2^{-n}` on the ray edge `c^n`), with its explicit tail modulus
`k ↦ k`.  Its truncations are finitely supported, the flow itself is not. -/
def geoPoint (c : Child b) : BaryComplete b := ratFlowPoint (geoFlow c) (fun k => k) (geo_tailMod c)

/-- The depth-`n` truncation of the geometric flow is within `2^{-k}` of the geometric point as soon
as `k ≤ n`. -/
theorem geoPoint_approx (c : Child b) {k n : TreeN} (hn : PathLE k n) :
    completedDist (embedBary (BaryPtE.mk (truncPt (geoFlow c) n))) (geoPoint c) ≤ TreeR.ofQ (eps k) :=
  trunc_converges (geoFlow c) (geo_tailMod c) hn

/-! ## Task 32B §1. Coordinate recovery (B1) -/

/-- For every depth `n ≥ depth e`, the edge coordinate of the depth-`n` truncation is `F e`. -/
theorem coordSeq_trunc_eq (F : RatFlow b) (μ : TreeN → TreeN) (h : RatTailMod F μ) (e : Word (Child b))
    {n : TreeN} (hn : PathLE (depth e) n) : (coordSeq (truncCSeq F μ h) e).seq n = F.fn e := by
  show realize (truncPt F n) e = F.fn e
  rw [realize_trunc, decide_eq_true hn, ind_true, one_mul]

/-- **B1. Coordinate recovery**: the completion point of a tail-controlled rational flow has exactly
the prescribed edge coordinates. -/
theorem coordC_ratFlowPoint (F : RatFlow b) (μ : TreeN → TreeN) (h : RatTailMod F μ)
    (e : Word (Child b)) : coordC (ratFlowPoint F μ h) e = TreeR.ofQ (F.fn e) :=
  TreeR.mkR_sound (seqEquiv_of_eventually_eq (depth e) fun _ hn => coordSeq_trunc_eq F μ h e hn)

/-- Coordinate recovery does not depend on the supplied tail modulus. -/
theorem coordC_ratFlowPoint_mod_indep (F : RatFlow b) {μ ν : TreeN → TreeN} (hμ : RatTailMod F μ)
    (hν : RatTailMod F ν) (e : Word (Child b)) :
    coordC (ratFlowPoint F μ hμ) e = coordC (ratFlowPoint F ν hν) e := by
  rw [coordC_ratFlowPoint, coordC_ratFlowPoint]

/-- The root address of a reconstructed point carries the coordinate `0`. -/
theorem coordC_ratFlowPoint_root (F : RatFlow b) (μ : TreeN → TreeN) (h : RatTailMod F μ) :
    coordC (ratFlowPoint F μ h) [] = 𝟘 := by
  rw [coordC_ratFlowPoint, F.root_zero]
  rfl

/-- **Compatibility with `ratFlowPoint_flowOfPt`**: for a rational point `p` (support depth `≤ N`),
the coordinates computed through the flow reconstruction are the rational coordinates of `p`, and
agree with those of the embedded point. -/
theorem coordC_ratFlowPoint_flowOfPt (p : BaryPt b) {N : TreeN}
    (hN : ∀ u, PathLT N (depth u) → p.coef.fn u = 𝟘) (e : Word (Child b)) :
    coordC (ratFlowPoint (flowOfPt p) (fun _ => N)
        (ratTailMod_of_finite (flowOfPt p) (fun _ he => realize_deep_of_supp p hN he))) e =
      TreeR.ofQ (realize p e) ∧
    coordC (ratFlowPoint (flowOfPt p) (fun _ => N)
        (ratTailMod_of_finite (flowOfPt p) (fun _ he => realize_deep_of_supp p hN he))) e =
      coordC (embedBary (BaryPtE.mk p)) e :=
  ⟨coordC_ratFlowPoint _ _ _ e, by rw [ratFlowPoint_flowOfPt p hN]⟩

/-- Coordinates of the geometric completion point. -/
theorem coordC_geoPoint (c : Child b) (e : Word (Child b)) :
    coordC (geoPoint c) e = TreeR.ofQ (geoFn c e) :=
  coordC_ratFlowPoint (geoFlow c) (fun k => k) (geo_tailMod c) e

/-- The geometric point has coordinate `2^{-(n+1)}` on the ray edge `c^(n+1)`. -/
theorem coordC_geoPoint_chain (c : Child b) (n : TreeN) :
    coordC (geoPoint c) (chainW c (succ n)) = TreeR.ofQ (eps (succ n)) := by
  rw [coordC_geoPoint, geoFn_chain]

/-! ## Task 32B §2. Finite real sums of coordinate sequences -/

/-- The pointwise finite sum of a list-indexed family of rational Cauchy data. -/
def sumSeqL {α : Type} : List α → (α → CSeq QStar) → CSeq QStar
  | [], _ => constSeq 𝟘
  | x :: l, S => addSeq (S x) (sumSeqL l S)

theorem sumSeqL_seq {α : Type} (S : α → CSeq QStar) :
    (l : List α) → (n : TreeN) → (sumSeqL l S).seq n = sumL l (fun x => (S x).seq n)
  | [], _ => rfl
  | x :: l, n => by
    show (S x).seq n + (sumSeqL l S).seq n = (S x).seq n + sumL l (fun x => (S x).seq n)
    rw [sumSeqL_seq S l n]

/-- A finite real sum of classes is the class of the pointwise sum. -/
theorem sumRL_mkR {α : Type} (S : α → CSeq QStar) :
    (l : List α) → sumRL l (fun x => TreeR.mkR (S x)) = TreeR.mkR (sumSeqL l S)
  | [] => rfl
  | x :: l => by
    show TreeR.mkR (S x) + sumRL l (fun x => TreeR.mkR (S x)) = TreeR.mkR (addSeq (S x) (sumSeqL l S))
    rw [sumRL_mkR S l]
    rfl

/-- Coordinates of completion points are nonnegative (proved from the flow-module realization
bound; the Task 31 statement `coordC_nonneg` lives in a module above the depth budget). -/
theorem flow_coordC_nonneg (x : BaryComplete b) (e : Word (Child b)) : 𝟘 ≤ coordC x e := by
  induction x using Quot.ind with | mk p => ?_
  exact RBound.zero_le_mkR _ fun n => by
    show 𝟘 ≤ realizeE (p.seq n) e
    induction p.seq n using Quot.ind with | mk q => exact flow_realize_nonneg q e

/-! ## Task 32B §3. Summed outgoing-flow inequalities (B2) -/

/-- **B2 (root).** The total coordinate flow out of the root is at most `1`. -/
theorem coordC_root_sum_le (x : BaryComplete b) :
    sumRL (Child.enum b) (fun c => coordC x [c]) ≤ 𝟙 := by
  induction x using Quot.ind with | mk p => ?_
  show sumRL (Child.enum b) (fun c => TreeR.mkR (coordSeq p [c])) ≤ TreeR.ofQ 𝟙
  rw [sumRL_mkR]
  refine RBound.mkR_le_ofQ _ TreeN.zero fun n _ => ?_
  rw [sumSeqL_seq]
  show sumL (Child.enum b) (fun c => realizeE (p.seq n) [c]) ≤ 𝟙
  induction p.seq n using Quot.ind with | mk q => ?_
  rw [← sumC_eq_sumL]
  exact realize_root_sum_le q

/-- **B2 (nonroot).** The total coordinate flow out of a nonroot vertex is at most its incoming
coordinate. -/
theorem coordC_child_sum_le (x : BaryComplete b) {v : Word (Child b)} (hv : v ≠ []) :
    sumRL (Child.enum b) (fun c => coordC x (c :: v)) ≤ coordC x v := by
  induction x using Quot.ind with | mk p => ?_
  show sumRL (Child.enum b) (fun c => TreeR.mkR (coordSeq p (c :: v))) ≤ TreeR.mkR (coordSeq p v)
  rw [sumRL_mkR]
  refine RBound.mkR_le_mkR _ _ TreeN.zero fun n _ => ?_
  rw [sumSeqL_seq]
  show sumL (Child.enum b) (fun c => realizeE (p.seq n) (c :: v)) ≤ realizeE (p.seq n) v
  induction p.seq n using Quot.ind with | mk q => ?_
  rw [← sumC_eq_sumL]
  exact realize_child_sum_le q hv

/-- The outgoing coordinate flow is nonnegative. -/
theorem coordC_out_sum_nonneg (x : BaryComplete b) (v : Word (Child b)) :
    𝟘 ≤ sumRL (Child.enum b) (fun c => coordC x (c :: v)) := by
  induction x using Quot.ind with | mk p => ?_
  show 𝟘 ≤ sumRL (Child.enum b) (fun c => TreeR.mkR (coordSeq p (c :: v)))
  rw [sumRL_mkR]
  refine RBound.zero_le_mkR _ fun n => ?_
  rw [sumSeqL_seq]
  exact sumL_nonneg fun c _ => by
    show 𝟘 ≤ realizeE (p.seq n) (c :: v)
    induction p.seq n using Quot.ind with | mk q => exact flow_realize_nonneg q _

/-- **The reconstructed real vertex defect** of a completion point: at the root `1` minus the root
outflow, at a nonroot vertex its incoming coordinate minus its outflow. -/
def vertexDefect (x : BaryComplete b) : Word (Child b) → TreeR QStar
  | [] => 𝟙 + -sumRL (Child.enum b) (fun c => coordC x [c])
  | d :: w => coordC x (d :: w) + -sumRL (Child.enum b) (fun c => coordC x (c :: d :: w))

theorem zero_le_sub_of_le {u w : TreeR QStar} (h : u ≤ w) : 𝟘 ≤ w + -u := by
  show TreeR.RNonneg (w + -u + -𝟘)
  rw [sub_zero']
  exact h

/-- **Vertex defects are nonnegative** (pointwise; no statement about their total sum). -/
theorem vertexDefect_nonneg (x : BaryComplete b) : (v : Word (Child b)) → 𝟘 ≤ vertexDefect x v
  | [] => zero_le_sub_of_le (coordC_root_sum_le x)
  | _ :: _ => zero_le_sub_of_le (coordC_child_sum_le x (fun h => nomatch h))

/-- On embedded rational points the vertex defect is the barycentric coefficient. -/
theorem vertexDefect_embed (p : BaryPt b) :
    (v : Word (Child b)) → vertexDefect (embedBary (BaryPtE.mk p)) v = TreeR.ofQ (p.coef.fn v)
  | [] => by
    show 𝟙 + -sumRL (Child.enum b) (fun c => coordC (embedBary (BaryPtE.mk p)) [c]) = _
    rw [sumRL_congr (g := fun c => TreeR.ofQ (realize p [c])) _ (fun c _ => coordC_embed _ _),
      sumRL_ofQ, ← sumC_eq_sumL, ← TreeR.ofQ_neg, ← TreeR.ofQ_one, ← TreeR.ofQ_add,
      realize_root_flow p, add_sub_cancel_right]
  | d :: w => by
    show coordC (embedBary (BaryPtE.mk p)) (d :: w) +
      -sumRL (Child.enum b) (fun c => coordC (embedBary (BaryPtE.mk p)) (c :: d :: w)) = _
    rw [sumRL_congr (g := fun c => TreeR.ofQ (realize p (c :: d :: w))) _ (fun c _ => coordC_embed _ _),
      coordC_embed, realizeE_mk, sumRL_ofQ, ← sumC_eq_sumL, ← TreeR.ofQ_neg, ← TreeR.ofQ_add,
      realize_flow p (List.cons_ne_nil d w), add_sub_cancel_right]

/-! ## Task 32B §4. Finite-coordinate domination (finite `L¹`) -/

/-- Rational one-sided finite domination: a finite sum of realization values over a duplicate-free
list is at most the corresponding sum for another point plus their distance. -/
theorem sumL_realize_le (p q : BaryPt b) {l : List (Word (Child b))} (hl : NodupL l) :
    sumL l (fun e => realize p e) ≤ sumL l (fun e => realize q e) + bdist q p := by
  refine le_trans (sumL_le (g := fun e => abs (realize p e + -realize q e) + realize q e)
    fun e _ => lower_of_abs (le_refl _)) ?_
  rw [sumL_add, add_comm, bdist_symm]
  exact add_le_add (le_refl _) (sumL_le_bdist p q hl)

/-- The same on extensional points. -/
theorem sumL_realizeE_le (x y : BaryPtE b) {l : List (Word (Child b))} (hl : NodupL l) :
    sumL l (fun e => realizeE x e) ≤ sumL l (fun e => realizeE y e) + bdistE y x := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  exact sumL_realize_le p q hl

/-- Rational finite `L¹` domination on extensional points. -/
theorem sumL_abs_realizeE_le (x y : BaryPtE b) {l : List (Word (Child b))} (hl : NodupL l) :
    sumL l (fun e => abs (realizeE x e + -realizeE y e)) ≤ bdistE x y := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  exact sumL_le_bdist p q hl

/-- **One-sided finite coordinate domination** for completion points: over any duplicate-free
finite list of edges, the total coordinate mass of `x` is at most that of `y` plus their completed
distance. -/
theorem sum_coordC_le_add (x y : BaryComplete b) {L : List (Word (Child b))} (hL : NodupL L) :
    sumRL L (fun e => coordC x e) ≤ sumRL L (fun e => coordC y e) + completedDist y x := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  show sumRL L (fun e => TreeR.mkR (coordSeq p e)) ≤
    sumRL L (fun e => TreeR.mkR (coordSeq q e)) + TreeR.mkR (distSeq q p)
  rw [sumRL_mkR, sumRL_mkR]
  refine RBound.mkR_le_mkR _ (addSeq _ _) TreeN.zero fun n _ => ?_
  show (sumSeqL L _).seq n ≤ (sumSeqL L _).seq n + bdistE (q.seq n) (p.seq n)
  rw [sumSeqL_seq, sumSeqL_seq]
  exact sumL_realizeE_le _ _ hL

/-- **M4. Finite-coordinate `L¹` domination**: for every duplicate-free finite list `L` of edge
addresses, `Σ_{e ∈ L} |coordC x e − coordC y e| ≤ completedDist x y`. -/
theorem sum_abs_coordC_le (x y : BaryComplete b) {L : List (Word (Child b))} (hL : NodupL L) :
    sumRL L (fun e => absR (coordC x e + -coordC y e)) ≤ completedDist x y := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  show sumRL L (fun e => TreeR.mkR (absSeq (addSeq (coordSeq p e) (negSeq (coordSeq q e))))) ≤
    TreeR.mkR (distSeq p q)
  rw [sumRL_mkR]
  refine RBound.mkR_le_mkR _ _ TreeN.zero fun n _ => ?_
  rw [sumSeqL_seq]
  exact sumL_abs_realizeE_le _ _ hL

/-! ## Task 32B §5. Proposition-level tail control of completion points -/

/-- **Finite shell mass** `T_{N,j}(x) = Σ_{N < depth e ≤ N + j} coordC x e`. -/
def shellMass (x : BaryComplete b) (N j : TreeN) : TreeR QStar :=
  sumRL (shellL b N j) (fun e => coordC x e)

theorem shellMass_nonneg (x : BaryComplete b) (N j : TreeN) : 𝟘 ≤ shellMass x N j := by
  induction x using Quot.ind with | mk p => ?_
  show 𝟘 ≤ sumRL (shellL b N j) (fun e => TreeR.mkR (coordSeq p e))
  rw [sumRL_mkR]
  refine RBound.zero_le_mkR _ fun n => ?_
  rw [sumSeqL_seq]
  exact sumL_nonneg fun e _ => by
    show 𝟘 ≤ realizeE (p.seq n) e
    induction p.seq n using Quot.ind with | mk q => exact flow_realize_nonneg q _

/-- **Tail bound from one rational representative**: if the `p.mod k`-th term of the Cauchy data
`p` is represented by the rational point `q`, then beyond the support depth of `q` every finite
deeper shell of `[p]` carries coordinate mass at most `eps k`.  (Finite `L¹` domination: the
shell mass of `q` is `0`, and the whole shell sum, not each coordinate, is compared.) -/
theorem shellMass_le_of_rep (p : BaryCSeq b) (k : TreeN) (q : BaryPt b)
    (hq : p.seq (p.mod k) = BaryPtE.mk q) {N : TreeN} (hN : PathLE (maxDepth q.coef.supp) N)
    (j : TreeN) : shellMass (BaryComplete.mk p) N j ≤ TreeR.ofQ (eps k) := by
  show sumRL (shellL b N j) (fun e => TreeR.mkR (coordSeq p e)) ≤ TreeR.ofQ (eps k)
  rw [sumRL_mkR]
  refine RBound.mkR_le_ofQ _ (p.mod k) fun n hn => ?_
  rw [sumSeqL_seq]
  have hd := p.isMod k (p.mod k) n (TreeN.le_refl _) hn
  rw [hq] at hd
  have h0 : sumL (shellL b N j) (fun e => realizeE (BaryPtE.mk q) e) = 𝟘 := sumL_eq_zero fun e he =>
    realize_deep_of_supp q (fun u hu => supp_depth_bound q u (TreeN.lt_of_le_of_lt hN hu))
      ((mem_shellL N j).mp he).1
  have hs := sumL_realizeE_le (p.seq n) (BaryPtE.mk q) (nodup_shellL (b := b) N j)
  rw [h0, zero_add] at hs
  exact le_trans hs hd

/-- **M5. Global tail control** (proposition level): for every completion point and every
precision `k` there is a depth `N₀` such that for every `N ≥ N₀` and every `j`, the shell mass
`T_{N,j}(x)` lies in `[0, eps k]`.  No function `k ↦ N₀` is asserted. -/
theorem tail_control (x : BaryComplete b) (k : TreeN) :
    ∃ N₀ : TreeN, ∀ N j, PathLE N₀ N → 𝟘 ≤ shellMass x N j ∧ shellMass x N j ≤ TreeR.ofQ (eps k) := by
  obtain ⟨p, rfl⟩ := exists_rep x
  obtain ⟨q, hq⟩ := Quot.exists_rep (p.seq (p.mod k))
  exact ⟨maxDepth q.coef.supp, fun N j hN =>
    ⟨shellMass_nonneg _ N j, shellMass_le_of_rep p k q hq.symm hN j⟩⟩

/-- The tail statement exactly in the requested form `∀ x k, ∃ N, ∀ j, 0 ≤ T_{N,j} ≤ eps k`. -/
theorem tail_control' (x : BaryComplete b) (k : TreeN) :
    ∃ N : TreeN, ∀ j, 𝟘 ≤ shellMass x N j ∧ shellMass x N j ≤ TreeR.ofQ (eps k) := by
  obtain ⟨N, hN⟩ := tail_control x k
  exact ⟨N, fun j => hN N j (TreeN.le_refl _)⟩

/-- A supplied coordinate tail modulus of a completion point (data, as in `RatTailMod`). -/
def CoordTailMod (x : BaryComplete b) (μ : TreeN → TreeN) : Prop :=
  ∀ k N j, PathLE (μ k) N → shellMass x N j ≤ TreeR.ofQ (eps k)

/-- **Tracked tail modulus (conditional on extra data)**: for Cauchy data `p` whose terms come with
specified rational representatives `r n`, the explicit function
`k ↦ maxDepth (r (p.mod k)).coef.supp` is a coordinate tail modulus of `[p]`.  Without such
representatives no modulus function is constructed. -/
theorem coordTailMod_of_reps (p : BaryCSeq b) (r : TreeN → BaryPt b)
    (hr : ∀ n, p.seq n = BaryPtE.mk (r n)) :
    CoordTailMod (BaryComplete.mk p) (fun k => maxDepth (r (p.mod k)).coef.supp) :=
  fun k _ j hN => shellMass_le_of_rep p k (r (p.mod k)) (hr _) hN j

/-- The shell masses of a reconstructed point are the rational shell flows. -/
theorem shellMass_ratFlowPoint (F : RatFlow b) (μ : TreeN → TreeN) (h : RatTailMod F μ)
    (N j : TreeN) : shellMass (ratFlowPoint F μ h) N j = TreeR.ofQ (sumL (shellL b N j) F.fn) := by
  unfold shellMass
  rw [sumRL_congr (g := fun e => TreeR.ofQ (F.fn e)) _ (fun e _ => coordC_ratFlowPoint F μ h e),
    sumRL_ofQ]

/-- A supplied rational tail modulus is a coordinate tail modulus of the reconstructed point. -/
theorem coordTailMod_ratFlowPoint (F : RatFlow b) (μ : TreeN → TreeN) (h : RatTailMod F μ) :
    CoordTailMod (ratFlowPoint F μ h) μ := fun k N j hN => by
  rw [shellMass_ratFlowPoint]
  exact TreeR.ofQ_le_ofQ (h k N j hN)

/-! ## Task 32B §6. Finite-coordinate approximation of the completed distance -/

/-- `D_N(x, y) = Σ_{1 ≤ depth e ≤ N} |coordC x e − coordC y e|`. -/
def coordDistN (x y : BaryComplete b) (N : TreeN) : TreeR QStar :=
  sumRL (shellL b TreeN.zero N) (fun e => absR (coordC x e + -coordC y e))

/-- **U1. Finite lower bound.** -/
theorem coordDistN_le (x y : BaryComplete b) (N : TreeN) : coordDistN x y N ≤ completedDist x y :=
  sum_abs_coordC_le x y (nodup_shellL TreeN.zero N)

/-- A point supported in depth `≤ N` has vanishing realization outside the shell `1..N`. -/
theorem realize_vanish_shell (c : BaryPt b) {N : TreeN} (hc : PathLE (maxDepth c.coef.supp) N)
    (e : Word (Child b)) (he : ¬ InL e (shellL b TreeN.zero N)) : realize c e = 𝟘 := by
  cases e with
  | nil => exact realize_root_zero c
  | cons d w =>
    cases TreeN.le_or_lt (depth (d :: w)) N with
    | inl hle =>
      refine absurd ((mem_shellL (e := d :: w) TreeN.zero N).mpr
        ⟨(TreeN.zero_lt_succ (depth w) : PathLT TreeN.zero (depth (d :: w))), ?_⟩) he
      rw [TreeN.add_zero]
      exact hle
    | inr hlt =>
      exact realize_deep_of_supp c (fun u hu => supp_depth_bound c u (TreeN.lt_of_le_of_lt hc hu)) hlt

theorem add_four_rearrange (ε D : QStar) :
    ε + ((ε + (D + ε)) + ε) = D + ((ε + ε) + (ε + ε)) := by
  rw [add_left_comm ε D ε, add_assoc D (ε + ε) ε, add_left_comm ε D, ← add_assoc ε (ε + ε) ε,
    ← add_assoc ε ε ε, add_assoc (ε + ε) ε ε]

/-- Rational core of U2: two points `s`, `t` that are `ε`-close to points `a`, `a'` supported in
depth `≤ N` are at distance at most their finite shell sum `1..N` plus `4ε`. -/
theorem bdist_le_shell_add (a a' s t : BaryPt b) {N : TreeN} (ha : PathLE (maxDepth a.coef.supp) N)
    (ha' : PathLE (maxDepth a'.coef.supp) N) {ε : QStar} (h1 : bdist a s ≤ ε) (h2 : bdist a' t ≤ ε) :
    bdist s t ≤ sumL (shellL b TreeN.zero N) (fun e => abs (realize s e + -realize t e)) +
      ((ε + ε) + (ε + ε)) := by
  have hl := nodup_shellL (b := b) TreeN.zero N
  have hD := bdist_witness a a' hl (realize_vanish_shell a ha) (realize_vanish_shell a' ha')
  have hT : sumL (shellL b TreeN.zero N) (fun e => abs (realize a e + -realize a' e)) ≤
      sumL (shellL b TreeN.zero N) (fun e => abs (realize a e + -realize s e)) +
        (sumL (shellL b TreeN.zero N) (fun e => abs (realize s e + -realize t e)) +
          sumL (shellL b TreeN.zero N) (fun e => abs (realize t e + -realize a' e))) := by
    rw [← sumL_add, ← sumL_add]
    exact sumL_le fun e _ => le_trans (abs_sub_le _ (realize s e) _)
      (add_le_add (le_refl _) (abs_sub_le _ (realize t e) _))
  have e1 := le_trans (sumL_le_bdist a s hl) h1
  have e2 : sumL (shellL b TreeN.zero N) (fun e => abs (realize t e + -realize a' e)) ≤ ε :=
    le_trans (sumL_le_bdist t a' hl) (by rw [bdist_symm]; exact h2)
  have hm : bdist a a' ≤ ε + (sumL (shellL b TreeN.zero N)
      (fun e => abs (realize s e + -realize t e)) + ε) := by
    rw [hD]
    exact le_trans hT (add_le_add e1 (add_le_add (le_refl _) e2))
  have tri : bdist s t ≤ bdist s a + (bdist a a' + bdist a' t) :=
    le_trans (bdist_triangle s a t) (add_le_add (le_refl _) (bdist_triangle a a' t))
  refine le_trans tri (le_trans (add_le_add (by rw [bdist_symm]; exact h1)
    (add_le_add hm h2)) (le_of_eq (add_four_rearrange _ _)))

/-- **U2. Approximation from below**: for every precision `k` there is a finite depth `N` with
`completedDist x y ≤ D_N(x, y) + eps k`. -/
theorem completedDist_le_coordDistN (x y : BaryComplete b) (k : TreeN) :
    ∃ N : TreeN, completedDist x y ≤ coordDistN x y N + TreeR.ofQ (eps k) := by
  obtain ⟨p, rfl⟩ := exists_rep x
  obtain ⟨q, rfl⟩ := exists_rep y
  obtain ⟨a, ha⟩ := Quot.exists_rep (p.seq (TreeN.maxN (p.mod (succ (succ k))) (q.mod (succ (succ k)))))
  obtain ⟨a', ha'⟩ := Quot.exists_rep (q.seq (TreeN.maxN (p.mod (succ (succ k))) (q.mod (succ (succ k)))))
  refine ⟨TreeN.maxN (maxDepth a.coef.supp) (maxDepth a'.coef.supp), ?_⟩
  show TreeR.mkR (distSeq p q) ≤ sumRL _ (fun e => TreeR.mkR (absSeq (addSeq (coordSeq p e)
    (negSeq (coordSeq q e))))) + TreeR.ofQ (eps k)
  rw [sumRL_mkR]
  refine RBound.mkR_le_mkR _ (addSeq _ (constSeq (eps k)))
    (TreeN.maxN (p.mod (succ (succ k))) (q.mod (succ (succ k)))) fun n hn => ?_
  have h1 := p.isMod (succ (succ k)) _ n (TreeN.le_maxN_left (p.mod (succ (succ k))) (q.mod (succ (succ k))))
    (TreeN.le_of_maxN_le_left hn)
  have h2 := q.isMod (succ (succ k)) _ n (TreeN.le_maxN_right (p.mod (succ (succ k))) (q.mod (succ (succ k))))
    (TreeN.le_of_maxN_le_right hn)
  rw [← ha] at h1
  rw [← ha'] at h2
  show bdistE (p.seq n) (q.seq n) ≤ (sumSeqL _ _).seq n + eps k
  rw [sumSeqL_seq]
  show bdistE (p.seq n) (q.seq n) ≤ sumL (shellL b TreeN.zero
    (TreeN.maxN (maxDepth a.coef.supp) (maxDepth a'.coef.supp)))
    (fun e => abs (realizeE (p.seq n) e + -realizeE (q.seq n) e)) + eps k
  revert h1 h2
  generalize p.seq n = z
  generalize q.seq n = w
  induction z using Quot.ind with | mk s => ?_
  induction w using Quot.ind with | mk t => ?_
  intro h1 h2
  rw [← eps_succ_add k, ← eps_succ_add (succ k)]
  exact bdist_le_shell_add a a' s t (TreeN.le_maxN_left _ _) (TreeN.le_maxN_right _ _) h1 h2

/-- Equal coordinates give vanishing finite coordinate distances. -/
theorem coordDistN_eq_zero (x y : BaryComplete b) (h : ∀ e, coordC x e = coordC y e) (N : TreeN) :
    coordDistN x y N = 𝟘 := by
  unfold coordDistN
  rw [sumRL_congr (g := fun _ => TreeR.ofQ 𝟘) _ fun e _ => by
      rw [h e, add_neg_cancel, TreeR.zero_def, absR_ofQ, abs_zero],
    sumRL_ofQ, sumL_eq_zero fun _ _ => rfl]
  rfl

/-- **U3 / S2. Coordinate injectivity**: completion points with equal edge coordinates are equal. -/
theorem coordC_injective {x y : BaryComplete b} (h : ∀ e, coordC x e = coordC y e) : x = y :=
  (completedDist_eq_zero_iff x y).mp (RBound.eq_zero_of_le_eps (completedDist_nonneg x y) fun k => by
    obtain ⟨N, hN⟩ := completedDist_le_coordDistN x y k
    rw [coordDistN_eq_zero x y h N, zero_add] at hN
    exact hN)

/-- Coordinates determine completion points. -/
theorem coordC_eq_iff (x y : BaryComplete b) : (∀ e, coordC x e = coordC y e) ↔ x = y :=
  ⟨coordC_injective, fun h _ => by rw [h]⟩

/-- **U4. Compatibility** with the injectivity of the rational embedding: on embedded points
coordinate injectivity is the injectivity of rational edge coordinates. -/
theorem realizeE_injective {x y : BaryPtE b} (h : ∀ e, realizeE x e = realizeE y e) : x = y :=
  embedBary_injective (coordC_injective fun e => by rw [coordC_embed, coordC_embed, h e])

theorem realize_eq_iff_eqv (p q : BaryPt b) : (∀ e, realize p e = realize q e) ↔ BaryPt.Eqv p q :=
  ⟨fun h => (mk_eq_mk_iff p q).mp (realizeE_injective h), fun h e => realize_eqv h e⟩

/-! ## Task 32B §7. Rational-flow injectivity corollaries -/

/-- Structure extensionality of rational flows (the remaining fields are propositions). -/
theorem RatFlow.ext_fn {F G : RatFlow b} (h : ∀ e, F.fn e = G.fn e) : F = G := by
  cases F with
  | mk f _ _ _ _ =>
    cases G with
    | mk g _ _ _ _ =>
      have hfg : f = g := funext h
      subst hfg
      rfl

/-- Equal coefficient functions give equal reconstructed points (any supplied moduli). -/
theorem ratFlowPoint_eq_of_fn (F G : RatFlow b) {μ ν : TreeN → TreeN} (hF : RatTailMod F μ)
    (hG : RatTailMod G ν) (h : ∀ e, F.fn e = G.fn e) : ratFlowPoint F μ hF = ratFlowPoint G ν hG :=
  coordC_injective fun e => by rw [coordC_ratFlowPoint, coordC_ratFlowPoint, h e]

/-- Equal reconstructed points have equal coefficient functions. -/
theorem fn_eq_of_ratFlowPoint_eq (F G : RatFlow b) {μ ν : TreeN → TreeN} (hF : RatTailMod F μ)
    (hG : RatTailMod G ν) (h : ratFlowPoint F μ hF = ratFlowPoint G ν hG) (e : Word (Child b)) :
    F.fn e = G.fn e :=
  TreeR.ofQ_injective (by rw [← coordC_ratFlowPoint F μ hF e, ← coordC_ratFlowPoint G ν hG e, h])

/-- **S3. Injective correspondence for tail-controlled rational flows.** -/
theorem ratFlowPoint_eq_iff (F G : RatFlow b) {μ ν : TreeN → TreeN} (hF : RatTailMod F μ)
    (hG : RatTailMod G ν) : ratFlowPoint F μ hF = ratFlowPoint G ν hG ↔ F = G :=
  ⟨fun h => RatFlow.ext_fn (fn_eq_of_ratFlowPoint_eq F G hF hG h),
    fun h => ratFlowPoint_eq_of_fn F G hF hG fun e => by rw [h]⟩

/-! ## Task 32B regression controls (arities `0, 1, 2, 4`)

Kept in this module because every module importing it would exceed the import-depth budget. -/

namespace Task32BTests

open BaryMetricExamples

theorem half_complement' : (𝟙 : QStar) + -eps TreeN.one = eps TreeN.one := by
  rw [← eps_zero (K := QStar)]
  exact eps_sub_succ TreeN.zero

theorem zero_lt_of_ofQ_pos {q : QStar} (h : 𝟘 < q) : TreeR.RPos (TreeR.ofQ q) :=
  (TreeR.pos_iff (TreeR.ofQ q)).1 (TreeR.ofQ_lt_ofQ h)

/-! ### `b = 0` -/

/-- `b = 0`: the root defect of every completion point is `1` (empty child sum). -/
theorem test_b0_root_defect (x : BaryComplete TreeN.zero) : vertexDefect x [] = 𝟙 := by
  show 𝟙 + -sumRL ([] : List (Child TreeN.zero)) (fun c => coordC x [c]) = 𝟙
  exact sub_zero' _

/-- `b = 0`: the root-only flow (the flow of the root vertex) has all completed coordinates `0`. -/
theorem test_b0_root_flow_coords (e : Word (Child TreeN.zero)) :
    coordC (ratFlowPoint (flowOfPt (vertexPt [])) (fun _ => TreeN.zero)
      (ratTailMod_of_finite _ (fun e' _ => flow_realize_root e'))) e = 𝟘 := by
  rw [coordC_ratFlowPoint]
  show TreeR.ofQ (realize (vertexPt []) e) = 𝟘
  rw [flow_realize_root]
  rfl

/-- `b = 0`: coordinate injectivity alone identifies all completion points. -/
theorem test_b0_coordinate_injective (x y : BaryComplete TreeN.zero) : x = y := by
  refine coordC_injective fun e => ?_
  cases e with
  | cons c _ => exact (Child.zero_empty c).elim
  | nil =>
    have hz : ∀ z : BaryComplete TreeN.zero, coordC z [] = 𝟘 := fun z => by
      induction z using Quot.ind with | mk p => ?_
      refine TreeR.mkR_sound (seqEquiv_of_eq fun n => ?_)
      show realizeE (p.seq n) [] = 𝟘
      induction p.seq n using Quot.ind with | mk q => exact realize_root_zero q
    rw [hz x, hz y]

/-! ### `b = 1`: a depth-two chain -/

def chainB1 : BaryPt TreeN.one := vertexPt [u1, u1]

theorem chainB1_supp : ∀ u, PathLT TreeN.two (depth u) → chainB1.coef.fn u = 𝟘 :=
  fun _ hu => pt_ne (fun e => by
    rw [e] at hu
    exact TreeN.lt_irrefl _ hu)

/-- The completion point of the chain flow. -/
def chainPoint : BaryComplete TreeN.one :=
  ratFlowPoint (flowOfPt chainB1) (fun _ => TreeN.two)
    (ratTailMod_of_finite (flowOfPt chainB1) (fun _ he => realize_deep_of_supp chainB1 chainB1_supp he))

/-- `b = 1`: both chain coordinates of the reconstructed point are `1` (B1). -/
theorem test_b1_chain_coords : coordC chainPoint [u1] = 𝟙 ∧ coordC chainPoint [u1, u1] = 𝟙 := by
  refine ⟨?_, ?_⟩
  · rw [chainPoint, coordC_ratFlowPoint]
    show TreeR.ofQ (realize (vertexPt [u1, u1]) [u1]) = TreeR.ofQ 𝟙
    rw [realize_vertex, xcoord_fn, ecoord_mem (u := [u1, u1]) (e := [u1]) (Or.inr (Or.inl rfl))]
  · rw [chainPoint, coordC_ratFlowPoint]
    show TreeR.ofQ (realize (vertexPt [u1, u1]) [u1, u1]) = TreeR.ofQ 𝟙
    rw [realize_vertex, xcoord_fn, ecoord_mem (u := [u1, u1]) (e := [u1, u1]) (Or.inl rfl)]

/-- `b = 1` positive coordinate-equality control: the chain point equals the embedded chain vertex,
proved through coordinate injectivity (not through `ratFlowPoint_flowOfPt`). -/
theorem test_b1_chain_eq_embed : chainPoint = embedBary (BaryPtE.mk chainB1) :=
  coordC_injective fun e => by
    rw [chainPoint, coordC_ratFlowPoint, coordC_embed]
    rfl

/-- `b = 1`: the full mass sits at the chain end: its vertex defect is `1`. -/
theorem test_b1_chain_end_defect : vertexDefect (embedBary (BaryPtE.mk chainB1)) [u1, u1] = 𝟙 := by
  rw [vertexDefect_embed]
  show TreeR.ofQ (pt [u1, u1] [u1, u1]) = TreeR.ofQ 𝟙
  rw [pt_self]

/-! ### `b = 2`: positive flows through two different children -/

def splitB2 : BaryPt TreeN.two :=
  mixPt (vertexPt [d0]) (vertexPt [d1]) (eps TreeN.one) (eps_nonneg _) (eps_le_one _)

/-- `b = 2`: the embedded split point has coordinates `1/2` on both first-level edges. -/
theorem test_b2_split_coords :
    coordC (embedBary (BaryPtE.mk splitB2)) [d0] = TreeR.ofQ (eps TreeN.one) ∧
      coordC (embedBary (BaryPtE.mk splitB2)) [d1] = TreeR.ofQ (eps TreeN.one) := by
  refine ⟨?_, ?_⟩
  · rw [coordC_embed, realizeE_mk]
    unfold splitB2
    rw [realize_mix, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn,
      ecoord_mem (u := [d0]) (e := [d0]) (Or.inl rfl),
      ecoord_not_mem (u := [d1]) (e := [d0]) (fun h => by
        cases h with
        | inl e => exact d0_ne_d1 (List.cons.inj e).1
        | inr h => exact h.elim),
      mul_one, mul_zero, add_zero, half_complement']
  · rw [coordC_embed, realizeE_mk]
    unfold splitB2
    rw [realize_mix, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn,
      ecoord_mem (u := [d1]) (e := [d1]) (Or.inl rfl),
      ecoord_not_mem (u := [d0]) (e := [d1]) (fun h => by
        cases h with
        | inl e => exact d0_ne_d1 (List.cons.inj e).1.symm
        | inr h => exact h.elim),
      mul_one, mul_zero, zero_add]

/-- `b = 2`: no root mass, so the summed root inequality is an equality (root defect `0`). -/
theorem test_b2_split_root_defect : vertexDefect (embedBary (BaryPtE.mk splitB2)) [] = 𝟘 := by
  rw [vertexDefect_embed]
  show TreeR.ofQ ((𝟙 + -eps TreeN.one) * pt [d0] [] + eps TreeN.one * pt [d1] []) = TreeR.ofQ 𝟘
  rw [pt_ne (a := [d0]) (x := ([] : Word (Child TreeN.two))) (fun e => nomatch e),
    pt_ne (a := [d1]) (x := ([] : Word (Child TreeN.two))) (fun e => nomatch e), mul_zero, mul_zero,
    add_zero]

/-- `b = 2`: a concrete finite-`L¹` distance bound from `sum_abs_coordC_le` over the two
first-level edges: `|1 − 0| + |0 − 1| = 2 ≤ completedDist (δ_[d0]) (δ_[d1])` (which equals `2`). -/
theorem test_b2_L1_bound :
    TreeR.ofQ (𝟙 + (𝟙 + 𝟘)) ≤ completedDist (embedBary (BaryPtE.mk (vertexPt [d0])))
      (embedBary (BaryPtE.mk (vertexPt [d1]))) ∧
    completedDist (embedBary (BaryPtE.mk (vertexPt [d0]))) (embedBary (BaryPtE.mk (vertexPt [d1]))) =
      TreeR.ofQ (𝟙 + 𝟙) := by
  have hnd : NodupL [[d0], [d1]] :=
    ⟨fun h => by
      cases h with
      | inl e => exact d0_ne_d1 (List.cons.inj e).1
      | inr h => exact h.elim, ⟨fun h => h.elim, trivial⟩⟩
  have hb := sum_abs_coordC_le (embedBary (BaryPtE.mk (vertexPt [d0])))
    (embedBary (BaryPtE.mk (vertexPt [d1]))) hnd
  have v00 : realize (vertexPt [d0]) [d0] = 𝟙 := by
    rw [realize_vertex, xcoord_fn, ecoord_mem (u := [d0]) (e := [d0]) (Or.inl rfl)]
  have v11 : realize (vertexPt [d1]) [d1] = 𝟙 := by
    rw [realize_vertex, xcoord_fn, ecoord_mem (u := [d1]) (e := [d1]) (Or.inl rfl)]
  have v01 : realize (vertexPt [d0]) [d1] = 𝟘 := by
    rw [realize_vertex, xcoord_fn]
    exact ecoord_not_mem (u := [d0]) (e := [d1]) (fun h => by
      cases h with
      | inl e => exact d0_ne_d1 (List.cons.inj e).1.symm
      | inr h => exact h.elim)
  have v10 : realize (vertexPt [d1]) [d0] = 𝟘 := by
    rw [realize_vertex, xcoord_fn]
    exact ecoord_not_mem (u := [d1]) (e := [d0]) (fun h => by
      cases h with
      | inl e => exact d0_ne_d1 (List.cons.inj e).1
      | inr h => exact h.elim)
  have hl : sumRL [[d0], [d1]] (fun e => absR (coordC (embedBary (BaryPtE.mk (vertexPt [d0]))) e +
      -coordC (embedBary (BaryPtE.mk (vertexPt [d1]))) e)) = TreeR.ofQ (𝟙 + (𝟙 + 𝟘)) := by
    rw [sumRL_congr (g := fun e => TreeR.ofQ (abs (realize (vertexPt [d0]) e +
        -realize (vertexPt [d1]) e))) _ (fun e _ => by
        rw [coordC_embed, coordC_embed, realizeE_mk, realizeE_mk, ← TreeR.ofQ_neg, ← TreeR.ofQ_add,
          absR_ofQ]),
      sumRL_ofQ]
    show TreeR.ofQ (abs (realize (vertexPt [d0]) [d0] + -realize (vertexPt [d1]) [d0]) +
      (abs (realize (vertexPt [d0]) [d1] + -realize (vertexPt [d1]) [d1]) + 𝟘)) = _
    rw [v00, v11, v01, v10, neg_zero, add_zero, zero_add, abs_neg, abs_of_zero_le zero_le_one]
    rw [add_zero]
  rw [hl] at hb
  exact ⟨hb, by rw [completedDist_embed, bdistE_mk, test_b2_siblings]⟩

/-! ### `b = 4`: a nontrivial mixture and the geometric flow -/

/-- `½ δ_[h0] + ½ δ_(h1 :: [h0])`. -/
def mixB4c : BaryPt four :=
  mixPt (vertexPt [h0]) (vertexPt [h1, h0]) (eps TreeN.one) (eps_nonneg _) (eps_le_one _)

/-- `b = 4`: the vertex defect at `[h0]` is the remaining mass `1/2`. -/
theorem test_b4_defect : vertexDefect (embedBary (BaryPtE.mk mixB4c)) [h0] = TreeR.ofQ (eps TreeN.one) := by
  rw [vertexDefect_embed]
  show TreeR.ofQ ((𝟙 + -eps TreeN.one) * pt [h0] [h0] + eps TreeN.one * pt [h1, h0] [h0]) = _
  rw [pt_self, pt_ne (a := [h1, h0]) (x := [h0]) (fun e => nomatch e), mul_one, mul_zero, add_zero,
    half_complement']

/-- **Strict summed-flow inequality** (`b = 4`): positive mass remains at `[h0]`, so the total
coordinate outflow of `[h0]` is strictly below its incoming coordinate. -/
theorem test_b4_strict_sum :
    sumRL (Child.enum four) (fun c => coordC (embedBary (BaryPtE.mk mixB4c)) (c :: [h0])) <
      coordC (embedBary (BaryPtE.mk mixB4c)) [h0] := by
  show TreeR.RPos (vertexDefect (embedBary (BaryPtE.mk mixB4c)) [h0])
  rw [test_b4_defect]
  exact zero_lt_of_ofQ_pos (eps_pos TreeN.one)

/-- Exact recovery of the first two nonzero coordinates of the geometric flow (`b = 4`). -/
theorem test_b4_geo_first_second :
    coordC (geoPoint h0) [h0] = TreeR.ofQ (eps TreeN.one) ∧
      coordC (geoPoint h0) [h0, h0] = TreeR.ofQ (eps TreeN.two) :=
  ⟨coordC_geoPoint_chain h0 TreeN.zero, coordC_geoPoint_chain h0 TreeN.one⟩

/-- The root coordinate of the geometric point is `0`. -/
theorem test_b4_geo_root : coordC (geoPoint h0) [] = 𝟘 := coordC_ratFlowPoint_root _ _ _

/-- A finite shell containing the two distinct coordinates `1/2` and `1/4`: the shell mass over
depths `1..2` is `1 − 1/4`. -/
theorem test_b4_geo_shell :
    shellMass (geoPoint h0) TreeN.zero TreeN.two = TreeR.ofQ (eps TreeN.zero + -eps TreeN.two) := by
  rw [geoPoint, shellMass_ratFlowPoint]
  exact congrArg TreeR.ofQ (geo_shell h0 TreeN.zero TreeN.two)

/-- The geometric tail modulus `k ↦ k` is a coordinate tail modulus of the geometric point. -/
theorem test_b4_geo_tail : CoordTailMod (geoPoint h0) (fun k => k) :=
  coordTailMod_ratFlowPoint (geoFlow h0) (fun k => k) (geo_tailMod h0)

/-- Zero coordinate-equality control: the geometric point and the root vertex differ in the
coordinate of `[h0]`, hence are different points. -/
theorem test_b4_geo_ne_root : geoPoint h0 ≠ embedBary (BaryPtE.mk (vertexPt [])) := by
  intro h
  have hc : coordC (geoPoint h0) [h0] = coordC (embedBary (BaryPtE.mk (vertexPt []))) [h0] := by
    rw [h]
  rw [test_b4_geo_first_second.1, coordC_embed, realizeE_mk, flow_realize_root] at hc
  have h3 := eps_pos (K := QStar) TreeN.one
  rw [TreeR.ofQ_injective hc] at h3
  exact lt_irrefl _ h3

end Task32BTests

/-! ## Task 32C §1. Completion points determine independent real flows -/

/-- The root coordinate of a completion point is `0` (proved from the relocated rational fact). -/
theorem flow_coordC_root (x : BaryComplete b) : coordC x [] = 𝟘 := by
  induction x using Quot.ind with | mk p => ?_
  show TreeR.mkR (coordSeq p []) = TreeR.mkR (constSeq 𝟘)
  exact TreeR.mkR_sound (seqEquiv_of_eq fun n => by
    show realizeE (p.seq n) [] = 𝟘
    induction p.seq n using Quot.ind with | mk q => exact realize_root_zero q)

/-- **Every completion point determines a real flow** (F1–F4 from the Task 32B theorems). -/
def flowOfC (x : BaryComplete b) : RealFlow b where
  fn := coordC x
  root_zero := flow_coordC_root x
  nonneg := flow_coordC_nonneg x
  root_out := coordC_root_sum_le x
  flow_le := fun _ hv => coordC_child_sum_le x hv

theorem flowOfC_fn (x : BaryComplete b) (e : Word (Child b)) : (flowOfC x).fn e = coordC x e := rfl

/-- The real shell masses of the coordinate flow are the Task 32B shell masses. -/
theorem realShell_coordC (x : BaryComplete b) (N j : TreeN) :
    realShell (coordC x) N j = shellMass x N j := rfl

/-- **Completion points satisfy the propositional real tail condition.** -/
theorem realTailCond_coordC (x : BaryComplete b) : RealTailCond (coordC x) := fun k => tail_control x k

/-- The tracked real tail condition of the coordinate flow is the Task 32B coordinate tail modulus. -/
theorem realTailMod_coordC_iff (x : BaryComplete b) (μ : TreeN → TreeN) :
    RealTailMod (coordC x) μ ↔ CoordTailMod x μ := Iff.rfl

/-- The reconstructed real weights of the coordinate flow are the Task 32B vertex defects. -/
theorem weightR_coordC (x : BaryComplete b) : (v : Word (Child b)) →
    weightR (coordC x) v = vertexDefect x v
  | [] => rfl
  | _ :: _ => rfl

/-! ## Task 32C §2. Rational flows as real flows -/

/-- **The real flow of a rational flow** (`ofQ` applied coordinatewise). -/
def RatFlow.toRealFlow (F : RatFlow b) : RealFlow b where
  fn := fun e => TreeR.ofQ (F.fn e)
  root_zero := by rw [F.root_zero]; rfl
  nonneg := fun e => TreeR.ofQ_le_ofQ (F.nonneg e)
  root_out := by
    rw [sumRL_ofQ, ← sumC_eq_sumL]
    exact TreeR.ofQ_le_ofQ F.root_out
  flow_le := fun v hv => by
    cases v with
    | nil => exact absurd rfl hv
    | cons c w =>
      rw [sumRL_ofQ, ← sumC_eq_sumL]
      exact TreeR.ofQ_le_ofQ (F.flow_le c w)

theorem RatFlow.toRealFlow_fn (F : RatFlow b) (e : Word (Child b)) :
    F.toRealFlow.fn e = TreeR.ofQ (F.fn e) := rfl

/-- A rational tail modulus is a tracked real tail modulus of the real flow. -/
theorem realTailMod_of_ratTailMod (F : RatFlow b) {μ : TreeN → TreeN} (h : RatTailMod F μ) :
    RealTailMod F.toRealFlow.fn μ := fun k M j hM => by
  show sumRL (shellL b M j) (fun e => TreeR.ofQ (F.fn e)) ≤ _
  rw [sumRL_ofQ]
  exact TreeR.ofQ_le_ofQ (h k M j hM)

/-- The real weights of a rational flow are the rational weights. -/
theorem weightR_toRealFlow (F : RatFlow b) : (v : Word (Child b)) →
    weightR F.toRealFlow.fn v = TreeR.ofQ (weightQ F.fn v)
  | [] => by
    show 𝟙 + -sumRL (Child.enum b) (fun c => TreeR.ofQ (F.fn [c])) = _
    rw [sumRL_ofQ, ← sumC_eq_sumL, ← TreeR.ofQ_one, ← TreeR.ofQ_neg, ← TreeR.ofQ_add]
    rfl
  | c :: v => by
    show TreeR.ofQ (F.fn (c :: v)) + -sumRL (Child.enum b) (fun d => TreeR.ofQ (F.fn (d :: c :: v))) = _
    rw [sumRL_ofQ, ← sumC_eq_sumL, ← TreeR.ofQ_neg, ← TreeR.ofQ_add]
    rfl

/-! ## Task 32C §3. Tracked rational approximation (M5) -/

/-- **The finite-coordinate error** `E_L(F, p) = Σ_{e ∈ L} |F e − ofQ (realizeE p e)|`. -/
def approxErr (F : Word (Child b) → TreeR QStar) (p : BaryPtE b) (L : List (Word (Child b))) :
    TreeR QStar :=
  sumRL L (fun e => absR (F e + -TreeR.ofQ (realizeE p e)))

/-- **Uniform tracked rational approximation**: the explicitly supplied rational barycentric points
`a k` approximate `F` within `eps k` on **every** finite duplicate-free edge family. -/
def TrackedRealApprox (F : Word (Child b) → TreeR QStar) (a : TreeN → BaryPtE b) : Prop :=
  ∀ (k : TreeN) (L : List (Word (Child b))), NodupL L → approxErr F (a k) L ≤ TreeR.ofQ (eps k)

/-- One coordinate of a tracked approximation. -/
theorem tracked_coord {F : Word (Child b) → TreeR QStar} {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) (k : TreeN) (e : Word (Child b)) :
    absR (F e + -TreeR.ofQ (realizeE (a k) e)) ≤ TreeR.ofQ (eps k) := by
  have h1 := h k [e] ⟨fun h' => h', trivial⟩
  unfold approxErr at h1
  rw [sumRL_single] at h1
  exact h1

/-! ## Task 32C §4. C1 — tracked approximations are metric Cauchy -/

/-- **C1 estimate**: `d₁(a_m, a_n) ≤ eps m + eps n` (common finite carrier, real triangle
inequality, transfer back to `QStar` through the order-reflecting embedding). -/
theorem tracked_bdistE_le {F : Word (Child b) → TreeR QStar} {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) (m n : TreeN) : bdistE (a m) (a n) ≤ eps m + eps n := by
  have key : ∀ x y : BaryPtE b, (∀ L : List (Word (Child b)), NodupL L →
      approxErr F x L ≤ TreeR.ofQ (eps m)) → (∀ L : List (Word (Child b)), NodupL L →
      approxErr F y L ≤ TreeR.ofQ (eps n)) → bdistE x y ≤ eps m + eps n := by
    intro x y hx hy
    induction x using Quot.ind with | mk p => ?_
    induction y using Quot.ind with | mk q => ?_
    have hl : NodupL (Green.nubL (appL (realizePot p).supp (realizePot q).supp)) := Green.nodup_nubL _
    show bdist p q ≤ _
    rw [bdist_witness p q hl
      (fun e he => (realizePot p).vanish e fun h => he ((Green.mem_nubL e _).mpr (inL_appL_left _ h)))
      (fun e he => (realizePot q).vanish e fun h => he ((Green.mem_nubL e _).mpr (inL_appL_right _ h)))]
    apply TreeR.le_of_ofQ_le
    rw [← sumRL_ofQ, TreeR.ofQ_add]
    refine TreeR.le_trans (sumRL_le (g := fun e => absR (F e + -TreeR.ofQ (realize p e)) +
      absR (F e + -TreeR.ofQ (realize q e))) _ fun e _ => ?_) ?_
    · rw [← absR_ofQ, TreeR.ofQ_add, TreeR.ofQ_neg]
      refine TreeR.le_trans (absR_sub_triangle _ (F e) _) (real_le_of_eq ?_)
      rw [absR_sub_comm (TreeR.ofQ (realize p e))]
    · rw [sumRL_add]
      exact TreeR.add_le_add (hx _ hl) (hy _ hl)
  exact key (a m) (a n) (h m) (h n)

/-- **C1. The tracked approximation is barycentric Cauchy data with modulus `k ↦ k + 1`.** -/
theorem tracked_isMod {F : Word (Child b) → TreeR QStar} {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) : BaryModulus a (fun k => succ k) := fun _ m n hm hn =>
  le_trans (tracked_bdistE_le h m n) (eps_add_eps_le_of_le hm hn)

/-- The Cauchy data of a tracked approximation. -/
def trackedCSeq (F : Word (Child b) → TreeR QStar) (a : TreeN → BaryPtE b)
    (h : TrackedRealApprox F a) : BaryCSeq b :=
  ⟨a, fun k => succ k, tracked_isMod h⟩

/-! ## Task 32C §5. C2 — reconstruction of the completion point -/

/-- **C2. The reconstructed completion point** (the class of the proved Cauchy data). -/
def reconstructTracked (F : Word (Child b) → TreeR QStar) (a : TreeN → BaryPtE b)
    (h : TrackedRealApprox F a) : BaryComplete b :=
  BaryComplete.mk (trackedCSeq F a h)

/-- The rational coordinates of a tracked approximation converge to the prescribed coordinate. -/
theorem tracked_converges {F : Word (Child b) → TreeR QStar} {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) (e : Word (Child b)) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (realizeE (a n) e)) (F e) := fun k =>
  ⟨k, fun n hn => by
    have h1 := tracked_coord h n e
    have he : TreeR.ofQ (eps (K := QStar) n) ≤ TreeR.ofQ (eps k) := TreeR.ofQ_le_ofQ (eps_le_eps hn)
    refine ⟨?_, ?_⟩
    · have h2 := ge_of_absR_sub_le h1
      rw [add_comm] at h2
      exact TreeR.le_trans h2 (TreeR.add_le_add_left _ he)
    · have h2 := le_of_absR_sub_le h1
      rw [add_comm] at h2
      exact TreeR.le_trans h2 (TreeR.add_le_add_left _ he)⟩

/-- **C2 / M8. Exact coordinate recovery**: `coordC (reconstructTracked F a h) e = F e`. -/
theorem coordC_reconstructTracked (F : Word (Child b) → TreeR QStar) (a : TreeN → BaryPtE b)
    (h : TrackedRealApprox F a) (e : Word (Child b)) : coordC (reconstructTracked F a h) e = F e :=
  TreeR.limit_unique (TreeR.ofQ_seq_converges (coordSeq (trackedCSeq F a h) e)) (tracked_converges h e)

/-- **C2a / M9. Independence of the approximation sequence.** -/
theorem reconstructTracked_indep (F : Word (Child b) → TreeR QStar) {a a' : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) (h' : TrackedRealApprox F a') :
    reconstructTracked F a h = reconstructTracked F a' h' :=
  coordC_injective fun e => by rw [coordC_reconstructTracked, coordC_reconstructTracked]

/-- **C2b.** Any Cauchy modulus presentation of the same approximation sequence gives the same
point. -/
theorem reconstructTracked_eq_mk (F : Word (Child b) → TreeR QStar) {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) (s : BaryCSeq b) (hs : ∀ n, s.seq n = a n) :
    BaryComplete.mk s = reconstructTracked F a h :=
  mk_eq_of_seq_eq hs

/-- **C2b (reindexing).** A slower reindexing `k ↦ a (ρ k)` with `k ≤ ρ k` is again a tracked
approximation, and it reconstructs the same point. -/
theorem tracked_reindex {F : Word (Child b) → TreeR QStar} {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) {ρ : TreeN → TreeN} (hρ : ∀ k, PathLE k (ρ k)) :
    TrackedRealApprox F (fun k => a (ρ k)) := fun k L hL =>
  TreeR.le_trans (h (ρ k) L hL) (TreeR.ofQ_le_ofQ (eps_le_eps (hρ k)))

theorem reconstructTracked_reindex {F : Word (Child b) → TreeR QStar} {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) {ρ : TreeN → TreeN} (hρ : ∀ k, PathLE k (ρ k)) :
    reconstructTracked F (fun k => a (ρ k)) (tracked_reindex h hρ) = reconstructTracked F a h :=
  reconstructTracked_indep F _ _

/-- **C2d. Root coordinate.** -/
theorem coordC_reconstructTracked_root (F : RealFlow b) (a : TreeN → BaryPtE b)
    (h : TrackedRealApprox F.fn a) : coordC (reconstructTracked F.fn a h) [] = 𝟘 := by
  rw [coordC_reconstructTracked]
  exact F.root_zero

/-! ## Task 32C §6. C3 — the converse and the exact image criterion -/

/-- **C3 (explicit form).** For specified Cauchy data `p`, the terms `p.seq (p.mod k)` are a tracked
approximation of the coordinates of `[p]` (finite `L¹` domination and the density estimate). -/
theorem tracked_of_rep (p : BaryCSeq b) :
    TrackedRealApprox (coordC (BaryComplete.mk p)) (fun k => p.seq (p.mod k)) := fun k L hL => by
  unfold approxErr
  rw [sumRL_congr (g := fun e => absR (coordC (BaryComplete.mk p) e +
    -coordC (embedBary (p.seq (p.mod k))) e)) _ (fun e _ => by
      show absR (coordC (BaryComplete.mk p) e + -TreeR.ofQ (realizeE (p.seq (p.mod k)) e)) =
        absR (coordC (BaryComplete.mk p) e + -coordC (embedBary (p.seq (p.mod k))) e)
      rw [coordC_embed])]
  refine TreeR.le_trans (sum_abs_coordC_le _ _ hL) ?_
  rw [completedDist_symm]
  exact dist_embed_seq_le p (TreeN.le_refl _)

/-- **C3 / M10.** Every completed coordinate family admits tracked rational approximations (a
proposition-level existence statement: a representative is used only inside the proof). -/
theorem tracked_exists_of_point (x : BaryComplete b) : ∃ a, TrackedRealApprox (coordC x) a := by
  obtain ⟨p, rfl⟩ := exists_rep x
  exact ⟨_, tracked_of_rep p⟩

/-- **M11. The exact image criterion** of the completed coordinate map. -/
theorem coordC_image_iff (F : Word (Child b) → TreeR QStar) :
    (∃ x : BaryComplete b, ∀ e, coordC x e = F e) ↔ ∃ a : TreeN → BaryPtE b, TrackedRealApprox F a := by
  constructor
  · intro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := tracked_exists_of_point x
    have hF : coordC x = F := funext hx
    rw [hF] at ha
    exact ⟨a, ha⟩
  · intro ⟨a, h⟩
    exact ⟨reconstructTracked F a h, coordC_reconstructTracked F a h⟩

/-- **Existence and uniqueness** under the tracked approximation condition. -/
theorem tracked_exists_unique (F : Word (Child b) → TreeR QStar) {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) :
    ∃ x : BaryComplete b, (∀ e, coordC x e = F e) ∧ ∀ y : BaryComplete b, (∀ e, coordC y e = F e) → y = x :=
  ⟨reconstructTracked F a h, coordC_reconstructTracked F a h, fun y hy =>
    coordC_injective fun e => by rw [hy, coordC_reconstructTracked]⟩

/-- Every point is the reconstruction from its own explicit tracked approximation. -/
theorem reconstructTracked_of_rep (p : BaryCSeq b) :
    reconstructTracked _ _ (tracked_of_rep p) = BaryComplete.mk p :=
  coordC_injective fun e => coordC_reconstructTracked _ _ _ e

/-! ## Task 32C §7. Rational-flow compatibility (M12) -/

/-- **C2c / M12.** For a rational flow with a supplied tail modulus, any tracked approximation of its
real flow reconstructs `ratFlowPoint`. -/
theorem reconstructTracked_ratFlow (F : RatFlow b) {μ : TreeN → TreeN} (hμ : RatTailMod F μ)
    {a : TreeN → BaryPtE b} (h : TrackedRealApprox F.toRealFlow.fn a) :
    reconstructTracked F.toRealFlow.fn a h = ratFlowPoint F μ hμ :=
  coordC_injective fun e => by rw [coordC_reconstructTracked, coordC_ratFlowPoint]; rfl

/-- The coordinates of `ratFlowPoint` form the real flow of the rational flow. -/
theorem coordC_ratFlowPoint_fn (F : RatFlow b) {μ : TreeN → TreeN} (hμ : RatTailMod F μ) :
    coordC (ratFlowPoint F μ hμ) = F.toRealFlow.fn :=
  funext fun e => coordC_ratFlowPoint F μ hμ e

/-- **Explicit tracked approximation of a rational flow**: the embedded truncations at the supplied
cutoffs `μ k`. -/
theorem tracked_ratFlow (F : RatFlow b) {μ : TreeN → TreeN} (hμ : RatTailMod F μ) :
    TrackedRealApprox F.toRealFlow.fn (fun k => BaryPtE.mk (truncPt F (μ k))) := by
  have h := tracked_of_rep (truncCSeq F μ hμ)
  have e1 : coordC (BaryComplete.mk (truncCSeq F μ hμ)) = F.toRealFlow.fn := coordC_ratFlowPoint_fn F hμ
  rw [e1] at h
  exact h

/-! ## Task 32C §8. Real-flow characterization -/

/-- **Characterization, completion side**: every completion point determines a real flow, with
propositional vanishing tails and (existential) tracked rational approximations. -/
theorem completion_point_flow (x : BaryComplete b) :
    (∀ e, (flowOfC x).fn e = coordC x e) ∧ RealTailCond (flowOfC x).fn ∧
      ∃ a, TrackedRealApprox (flowOfC x).fn a :=
  ⟨fun _ => rfl, realTailCond_coordC x, tracked_exists_of_point x⟩

/-- A tracked approximation alone forces the local flow laws F1–F4 (as the coordinates of the
reconstructed point). -/
theorem realFlow_of_tracked {F : Word (Child b) → TreeR QStar} {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) : ∃ G : RealFlow b, G.fn = F :=
  ⟨flowOfC (reconstructTracked F a h), funext (coordC_reconstructTracked F a h)⟩

/-- A tracked approximation forces the propositional tail condition. -/
theorem realTailCond_of_tracked {F : Word (Child b) → TreeR QStar} {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F a) : RealTailCond F := by
  have h1 := realTailCond_coordC (reconstructTracked F a h)
  rw [funext (coordC_reconstructTracked F a h)] at h1
  exact h1

/-- **Characterization, flow side**: a real flow with a supplied valid tracked approximation
determines a unique completion point whose coordinates are exactly the flow. -/
theorem realFlow_tracked_point (F : RealFlow b) {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox F.fn a) :
    ∃ x : BaryComplete b, (∀ e, coordC x e = F.fn e) ∧
      ∀ y : BaryComplete b, (∀ e, coordC y e = F.fn e) → y = x :=
  tracked_exists_unique F.fn h

/-! ## Task 32C §9. The stronger surjectivity question (conditional) -/

-- `BaryChoice` (Task 32C) now lives, unchanged, in `LocalStar.BarycentricChoiceCodes` (Task 32D).

/-- **Approximability at every precision (unconditional)**: a real flow with the propositional
tail condition admits, for each precision separately, a rational point within `eps k` uniformly on
all finite duplicate-free edge families. -/
theorem realFlow_approx_each (F : RealFlow b) (hT : RealTailCond F.fn) (k : TreeN) :
    ∃ p : BaryPtE b, ∀ L : List (Word (Child b)), NodupL L → approxErr F.fn p L ≤ TreeR.ofQ (eps k) := by
  obtain ⟨q, hq⟩ := realFlow_rat_dense F hT k
  exact ⟨BaryPtE.mk q, hq⟩

/-- **S4. Conditional surjectivity**: under `BaryChoice b`, every real flow with the propositional
tail condition is the coordinate family of a (unique) completion point. -/
theorem realFlow_surj_of_choice (hC : BaryChoice b) (F : RealFlow b) (hT : RealTailCond F.fn) :
    ∃ x : BaryComplete b, ∀ e, coordC x e = F.fn e := by
  obtain ⟨f, hf⟩ := hC (fun k p => ∀ L : List (Word (Child b)), NodupL L →
    approxErr F.fn p L ≤ TreeR.ofQ (eps k)) (realFlow_approx_each F hT)
  exact (coordC_image_iff F.fn).mpr ⟨f, hf⟩

/-- **S4 (characterization form)**: under `BaryChoice b`, a real flow is a completed coordinate
family exactly when it satisfies the propositional tail condition.  (The direction `→` is
unconditional.) -/
theorem realFlow_image_iff_tail_of_choice (hC : BaryChoice b) (F : RealFlow b) :
    (∃ x : BaryComplete b, ∀ e, coordC x e = F.fn e) ↔ RealTailCond F.fn :=
  ⟨fun ⟨x, hx⟩ => by
    have h1 := realTailCond_coordC x
    rw [funext hx] at h1
    exact h1, realFlow_surj_of_choice hC F⟩
/-! ## Task 32C §10. Finite real barycentric points as real flows -/

/-- **The real flow of a finite real barycentric point** (its real realization). -/
def realFlowOfPtR (p : BaryPtR b) : RealFlow b :=
  coefFlow (nodup_dedupL p.supp) p.coef p.nonneg p.total_one

theorem realFlowOfPtR_fn (p : BaryPtR b) (e : Word (Child b)) :
    (realFlowOfPtR p).fn e = realizeR p e := rfl

theorem vanish_dedup (p : BaryPtR b) : ∀ v, ¬ InL v (dedupL p.supp) → p.coef v = 𝟘 :=
  fun v hv => p.vanish v fun h => hv ((mem_dedupL p.supp v).mpr h)

/-- The real flow of a finite real point has finite support: an explicit tracked tail modulus. -/
theorem realFlowOfPtR_tailMod (p : BaryPtR b) :
    RealTailMod (realFlowOfPtR p).fn (fun _ => maxDepth (dedupL p.supp)) :=
  coefRealize_tailMod _ _

/-- The real flow of a finite real point vanishes beyond the support depth. -/
theorem realFlowOfPtR_deep (p : BaryPtR b) {e : Word (Child b)}
    (he : PathLT (maxDepth (dedupL p.supp)) (depth e)) : (realFlowOfPtR p).fn e = 𝟘 :=
  coefRealize_deep _ _ he

/-- **Reconstructed weights are the original coefficients.** -/
theorem weightR_realFlowOfPtR (p : BaryPtR b) (v : Word (Child b)) :
    weightR (realFlowOfPtR p).fn v = p.coef v :=
  weightR_coefRealize (nodup_dedupL p.supp) (vanish_dedup p) p.total_one v

/-- **Stabilization**: from the support depth on, the finite real truncation coefficients are the
original coefficients. -/
theorem truncCoefR_realFlowOfPtR (p : BaryPtR b) {N : TreeN}
    (hN : PathLE (maxDepth (dedupL p.supp)) N) (v : Word (Child b)) :
    truncCoefR (realFlowOfPtR p).fn N v = p.coef v :=
  truncCoefR_coefRealize (nodup_dedupL p.supp) (vanish_dedup p) p.total_one hN v

/-- **Compatibility with the rational embedding**: for a rational point, the real flow of `toReal p`
is the coordinate family of its embedded completion point. -/
theorem realFlowOfPtR_toReal (p : BaryPt b) (e : Word (Child b)) :
    (realFlowOfPtR (toReal p)).fn e = coordC (embedBary (BaryPtE.mk p)) e := by
  rw [realFlowOfPtR_fn, realizeR_toReal, coordC_embed, realizeE_mk]

/-- A finite real point satisfies the propositional tail condition. -/
theorem realTailCond_ofPtR (p : BaryPtR b) : RealTailCond (realFlowOfPtR p).fn :=
  realTailCond_of_mod _ (realFlowOfPtR_tailMod p)

/-- **Conditional embedding of finite real points**: under `BaryChoice b`, every finite real
barycentric point has a unique completion point with its real coordinates. -/
theorem embedR_of_choice (hC : BaryChoice b) (p : BaryPtR b) :
    ∃ x : BaryComplete b, (∀ e, coordC x e = realizeR p e) ∧
      ∀ y : BaryComplete b, (∀ e, coordC y e = realizeR p e) → y = x := by
  obtain ⟨x, hx⟩ := realFlow_surj_of_choice hC (realFlowOfPtR p) (realTailCond_ofPtR p)
  exact ⟨x, hx, fun y hy => coordC_injective fun e => by rw [hy, hx]; rfl⟩

/-- A finite real point with a **supplied** tracked approximation embeds unconditionally. -/
theorem embedR_of_tracked (p : BaryPtR b) {a : TreeN → BaryPtE b}
    (h : TrackedRealApprox (realizeR p) a) :
    ∃ x : BaryComplete b, (∀ e, coordC x e = realizeR p e) ∧
      ∀ y : BaryComplete b, (∀ e, coordC y e = realizeR p e) → y = x :=
  tracked_exists_unique _ h

/-! ## Task 32C §11. Constant approximations and ray flows -/

/-- **A rational point is its own tracked approximation** (constant sequence). -/
theorem tracked_const (q : BaryPtE b) :
    TrackedRealApprox (fun e => TreeR.ofQ (realizeE q e)) (fun _ => q) := fun k L _ => by
  have h0 : approxErr (fun e => TreeR.ofQ (realizeE q e)) q L = 𝟘 := sumRL_eq_zero _ fun e _ => by
    rw [add_neg_cancel]
    exact absR_zero
  rw [h0]
  exact TreeR.ofQ_le_ofQ (eps_nonneg k)

/-- The reconstruction from a constant approximation is the embedded point. -/
theorem reconstructTracked_const (q : BaryPtE b) :
    reconstructTracked _ _ (tracked_const q) = embedBary q :=
  coordC_injective fun e => by rw [coordC_reconstructTracked, coordC_embed]

/-- Indicator of the ray `c, c, c, …` (all letters equal to `c`). -/
def rayInd (c : Child b) : Word (Child b) → QStar
  | [] => 𝟙
  | d :: w => pt c d * rayInd c w

/-- The **ray flow**: unit flow on every edge of the ray through `c`, zero elsewhere. -/
def rayFn (c : Child b) : Word (Child b) → QStar
  | [] => 𝟘
  | d :: w => rayInd c (d :: w)

theorem rayInd_nonneg (c : Child b) : (v : Word (Child b)) → 𝟘 ≤ rayInd c v
  | [] => zero_le_one
  | _ :: w => mul_nonneg (pt_nonneg _ _) (rayInd_nonneg c w)

theorem childQ_rayFn (c : Child b) (v : Word (Child b)) : childQ (rayFn c) v = rayInd c v := by
  unfold childQ
  rw [sumC_eq_sumL]
  exact sumL_pt_mem (Child.nodup_enum b) (Child.mem_enum b c) (fun _ => rayInd c v)

/-- The ray flow is a rational (hence real) flow: local conservation holds **with equality**. -/
def rayFlow (c : Child b) : RatFlow b where
  fn := rayFn c
  root_zero := rfl
  nonneg := fun e => match e with
    | [] => le_refl _
    | _ :: _ => rayInd_nonneg c _
  root_out := by rw [childQ_rayFn]; exact le_refl _
  flow_le := fun d w => by rw [childQ_rayFn]; exact le_refl _

/-- Every reconstructed weight of the ray flow vanishes (no mass is ever deposited). -/
theorem weightR_rayFlow (c : Child b) (v : Word (Child b)) :
    weightR (rayFlow c).toRealFlow.fn v = 𝟘 := by
  rw [weightR_toRealFlow]
  cases v with
  | nil =>
    show TreeR.ofQ (𝟙 + -childQ (rayFn c) []) = 𝟘
    rw [childQ_rayFn]
    show TreeR.ofQ (𝟙 + -𝟙) = 𝟘
    rw [add_neg_cancel]
    rfl
  | cons d w =>
    show TreeR.ofQ (rayInd c (d :: w) + -childQ (rayFn c) (d :: w)) = 𝟘
    rw [childQ_rayFn, add_neg_cancel]
    rfl

/-- Every level of the ray flow carries the full unit mass. -/
theorem levelR_rayFlow (c : Child b) (N : TreeN) : levelR (rayFlow c).toRealFlow.fn (succ N) = 𝟙 := by
  have h := realMass_telescope (rayFlow c).toRealFlow.fn N
  rw [sumRL_eq_zero _ (fun v _ => weightR_rayFlow c v), zero_add] at h
  exact h

/-- **E6. Local conservation does not imply summable tails**: the ray flow is a real flow without
the propositional tail condition. -/
theorem not_realTailCond_rayFlow (c : Child b) : ¬ RealTailCond (rayFlow c).toRealFlow.fn := by
  intro hT
  obtain ⟨N, hN⟩ := hT (succ TreeN.zero)
  have h1 := (hN N (succ TreeN.zero) (TreeN.le_refl N)).2
  rw [realShell_one, levelR_rayFlow] at h1
  have h2 : TreeR.ofQ (eps (K := QStar) (succ TreeN.zero)) < 𝟙 := by
    have h3 := TreeR.ofQ_lt_ofQ (eps_succ_lt (K := QStar) TreeN.zero)
    rw [eps_zero] at h3
    exact h3
  exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt h1 h2)

/-- Consequently the ray flow is **not** the coordinate family of any completion point. -/
theorem rayFlow_not_point (c : Child b) :
    ¬ ∃ x : BaryComplete b, ∀ e, coordC x e = (rayFlow c).toRealFlow.fn e := fun ⟨x, hx⟩ => by
  have h1 := realTailCond_coordC x
  rw [funext hx] at h1
  exact not_realTailCond_rayFlow c h1

/-- Nor does the ray flow admit a tracked rational approximation. -/
theorem rayFlow_not_tracked (c : Child b) (a : TreeN → BaryPtE b) :
    ¬ TrackedRealApprox (rayFlow c).toRealFlow.fn a := fun h =>
  not_realTailCond_rayFlow c (realTailCond_of_tracked h)

/-! ## Task 32C tests (E1–E6) -/

namespace Task32CTests

open BaryMetricExamples Task32BTests

/-! ### E1 — zero arity -/

def rootE0 : BaryPtE TreeN.zero := BaryPtE.mk (vertexPt [])

/-- E1: the root-only flow vanishes on every edge. -/
theorem test_E1_flow (e : Word (Child TreeN.zero)) :
    TreeR.ofQ (realizeE rootE0 e) = (𝟘 : TreeR QStar) := by
  show TreeR.ofQ (realize (vertexPt []) e) = 𝟘
  rw [flow_realize_root]
  rfl

/-- E1: its tracked reconstruction has all coordinates zero. -/
theorem test_E1_coords (e : Word (Child TreeN.zero)) :
    coordC (reconstructTracked _ _ (tracked_const rootE0)) e = 𝟘 := by
  rw [coordC_reconstructTracked]
  exact test_E1_flow e

/-- E1: it is the only completion point for `b = 0`. -/
theorem test_E1_unique (x : BaryComplete TreeN.zero) :
    x = reconstructTracked _ _ (tracked_const rootE0) :=
  test_b0_coordinate_injective _ _

/-- E1: the root weight of the root-only real flow is `1`. -/
theorem test_E1_weight : weightR (realFlowOfPtR (toReal (vertexPt (b := TreeN.zero) []))).fn [] = 𝟙 := by
  rw [weightR_realFlowOfPtR]
  show TreeR.ofQ (pt ([] : Word (Child TreeN.zero)) []) = 𝟙
  rw [pt_self]
  rfl

/-! ### E2 — unary chain -/

/-- E2: exact real-coordinate reconstruction of the depth-two chain. -/
theorem test_E2_coords :
    coordC (reconstructTracked _ _ (tracked_const (BaryPtE.mk chainB1))) [u1] = 𝟙 ∧
      coordC (reconstructTracked _ _ (tracked_const (BaryPtE.mk chainB1))) [u1, u1] = 𝟙 := by
  rw [reconstructTracked_const, ← test_b1_chain_eq_embed]
  exact test_b1_chain_coords

/-- E2: the reconstructed real weight at the chain end is the full mass. -/
theorem test_E2_weight : weightR (realFlowOfPtR (toReal chainB1)).fn [u1, u1] = 𝟙 := by
  rw [weightR_realFlowOfPtR]
  show TreeR.ofQ (pt [u1, u1] [u1, u1]) = 𝟙
  rw [pt_self]
  rfl

/-! ### E3 — binary branching -/

/-- E3: positive flow `1/2` through both first-level edges is recovered exactly. -/
theorem test_E3_coords :
    coordC (reconstructTracked _ _ (tracked_const (BaryPtE.mk splitB2))) [d0] = TreeR.ofQ (eps TreeN.one) ∧
      coordC (reconstructTracked _ _ (tracked_const (BaryPtE.mk splitB2))) [d1] =
        TreeR.ofQ (eps TreeN.one) := by
  rw [reconstructTracked_const]
  exact test_b2_split_coords

/-- E3: the two child flows are strictly positive. -/
theorem test_E3_pos :
    TreeR.RPos (coordC (reconstructTracked _ _ (tracked_const (BaryPtE.mk splitB2))) [d0]) := by
  rw [test_E3_coords.1]
  exact zero_lt_of_ofQ_pos (eps_pos TreeN.one)

/-! ### E4 — four children -/

/-- E4: the reconstructed mixture `½ δ_[h0] + ½ δ_[h1,h0]` keeps mass `1/2` at `[h0]`. -/
theorem test_E4_defect :
    vertexDefect (reconstructTracked _ _ (tracked_const (BaryPtE.mk mixB4c))) [h0] =
      TreeR.ofQ (eps TreeN.one) := by
  rw [reconstructTracked_const]
  exact test_b4_defect

/-- E4: the real weight of the finite real point agrees with its coefficient `1/2`. -/
theorem test_E4_weight :
    weightR (realFlowOfPtR (toReal mixB4c)).fn [h0] = TreeR.ofQ (eps TreeN.one) := by
  rw [weightR_realFlowOfPtR]
  show TreeR.ofQ ((𝟙 + -eps TreeN.one) * pt [h0] [h0] + eps TreeN.one * pt [h1, h0] [h0]) = _
  rw [pt_self, pt_ne (a := [h1, h0]) (x := [h0]) (fun e => nomatch e), mul_one, mul_zero, add_zero,
    half_complement']

/-! ### E5 — the infinite geometric flow -/

/-- E5: the general reconstruction theorem reproduces the geometric point. -/
theorem test_E5_point :
    reconstructTracked _ _ (tracked_ratFlow (geoFlow h0) (geo_tailMod h0)) = geoPoint h0 :=
  reconstructTracked_ratFlow _ _ _

/-- E5: exact recovery of the first coordinate `1/2` from the tracked data. -/
theorem test_E5_coord :
    coordC (reconstructTracked _ _ (tracked_ratFlow (geoFlow h0) (geo_tailMod h0))) [h0] =
      TreeR.ofQ (eps TreeN.one) := by
  rw [test_E5_point]
  exact test_b4_geo_first_second.1

/-! ### E6 — missing global summability -/

/-- E6: the ray flow carries unit flow along the ray (`b = 1` and `b = 4`). -/
theorem test_E6_values : (rayFlow u1).fn [u1, u1] = 𝟙 ∧ (rayFlow h0).fn [h0, h0, h0] = 𝟙 ∧
    (rayFlow h0).fn [h1, h0] = 𝟘 := by
  refine ⟨?_, ?_, ?_⟩
  · show pt u1 u1 * (pt u1 u1 * 𝟙) = 𝟙
    rw [pt_self, one_mul, one_mul]
  · show pt h0 h0 * (pt h0 h0 * (pt h0 h0 * 𝟙)) = 𝟙
    rw [pt_self, one_mul, one_mul, one_mul]
  · show pt h0 h1 * (pt h0 h0 * 𝟙) = 𝟘
    rw [pt_ne (a := h0) (x := h1) (fun e => nomatch e), zero_mul]

/-- E6: local conservation without summable tails (`b = 1`, `b = 2`, `b = 4`). -/
theorem test_E6_no_tail : ¬ RealTailCond (rayFlow u1).toRealFlow.fn ∧
    ¬ RealTailCond (rayFlow d0).toRealFlow.fn ∧ ¬ RealTailCond (rayFlow h0).toRealFlow.fn :=
  ⟨not_realTailCond_rayFlow u1, not_realTailCond_rayFlow d0, not_realTailCond_rayFlow h0⟩

/-- E6: the ray flow is not a completed coordinate family. -/
theorem test_E6_not_point : ¬ ∃ x : BaryComplete four, ∀ e, coordC x e = (rayFlow h0).toRealFlow.fn e :=
  rayFlow_not_point h0

end Task32CTests

/-! ## Task 32D §C. `ChoiceNN`-conditional surjectivity (route A) -/

/-- **S3 / M5. Conditional surjectivity under the Foundation principle `ChoiceNN`**: every real flow
with the propositional tail condition is the coordinate family of a completion point.  (Route A:
`ChoiceNN → BaryChoice b` through the surjective decoder `baryDecode b`, then
`realFlow_surj_of_choice`.) -/
theorem realFlow_surj_of_choiceNN (hN : TreeR.ChoiceNN) (F : RealFlow b) (hT : RealTailCond F.fn) :
    ∃ x : BaryComplete b, ∀ e, coordC x e = F.fn e :=
  realFlow_surj_of_choice (baryChoice_of_choiceNN hN) F hT

/-- **S3. Image characterization under `ChoiceNN`**: a real flow is a completed coordinate family
exactly when it satisfies the propositional tail condition (`→` holds without `ChoiceNN`). -/
theorem realFlow_image_iff_tail_of_choiceNN (hN : TreeR.ChoiceNN) (F : RealFlow b) :
    (∃ x : BaryComplete b, ∀ e, coordC x e = F.fn e) ↔ RealTailCond F.fn :=
  realFlow_image_iff_tail_of_choice (baryChoice_of_choiceNN hN) F

/-- Under `ChoiceNN`, the completion point of a tail-controlled real flow exists and is unique. -/
theorem realFlow_exists_unique_of_choiceNN (hN : TreeR.ChoiceNN) (F : RealFlow b)
    (hT : RealTailCond F.fn) :
    ∃ x : BaryComplete b, (∀ e, coordC x e = F.fn e) ∧
      ∀ y : BaryComplete b, (∀ e, coordC y e = F.fn e) → y = x := by
  obtain ⟨x, hx⟩ := realFlow_surj_of_choiceNN hN F hT
  exact ⟨x, hx, fun y hy => coordC_injective fun e => by rw [hy, hx]⟩

/-- Under `ChoiceNN`, a tail-controlled real flow has a (selected, not constructed) tracked rational
approximation sequence. -/
theorem tracked_exists_of_choiceNN (hN : TreeR.ChoiceNN) (F : RealFlow b) (hT : RealTailCond F.fn) :
    ∃ a : TreeN → BaryPtE b, TrackedRealApprox F.fn a :=
  baryChoice_of_choiceNN hN _ (realFlow_approx_each F hT)

/-- Under `ChoiceNN`, every finite real barycentric point embeds (uniquely) into the completion. -/
theorem embedR_of_choiceNN (hN : TreeR.ChoiceNN) (p : BaryPtR b) :
    ∃ x : BaryComplete b, (∀ e, coordC x e = realizeR p e) ∧
      ∀ y : BaryComplete b, (∀ e, coordC y e = realizeR p e) → y = x :=
  embedR_of_choice (baryChoice_of_choiceNN hN) p

/-! ## Task 32D §D. Explicit tracked approximation and choice-free reconstruction (route B) -/

/-- **The explicit tracked sequence** of a represented real flow with supplied tail modulus `μ`. -/
def repTracked {F : RealFlow b} (R : RealFlowRep F) (μ : TreeN → TreeN) : TreeN → BaryPtE b :=
  fun k => BaryPtE.mk (repApproxSeq R μ k)

/-- **S4. Explicit tracked approximation** from supplied representatives and a supplied tail
modulus (no selection principle). -/
theorem trackedRealApprox_rep {F : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) : TrackedRealApprox F.fn (repTracked R μ) :=
  fun k L hL => repApproxSeq_err R hμ k L hL

/-- **S5. The choice-free reconstruction** of an explicitly represented real flow (a `Type`-valued
construction: the class of the explicit Cauchy data `trackedCSeq`). -/
def reconstructRep {F : RealFlow b} (R : RealFlowRep F) (μ : TreeN → TreeN)
    (hμ : RealTailMod F.fn μ) : BaryComplete b :=
  reconstructTracked F.fn (repTracked R μ) (trackedRealApprox_rep R hμ)

/-- Exact coordinate recovery for the explicit reconstruction. -/
theorem coordC_reconstructRep {F : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) (e : Word (Child b)) : coordC (reconstructRep R μ hμ) e = F.fn e :=
  coordC_reconstructTracked F.fn _ _ e

/-- Uniqueness: every completion point with the coordinates of `F` is the explicit reconstruction. -/
theorem reconstructRep_unique {F : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) (y : BaryComplete b) (hy : ∀ e, coordC y e = F.fn e) :
    y = reconstructRep R μ hμ :=
  coordC_injective fun e => by rw [hy, coordC_reconstructRep]

/-- The explicit reconstruction depends neither on the representatives nor on the tail modulus. -/
theorem reconstructRep_indep {F : RealFlow b} (R R' : RealFlowRep F) {μ μ' : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) (hμ' : RealTailMod F.fn μ') :
    reconstructRep R μ hμ = reconstructRep R' μ' hμ' :=
  reconstructRep_unique R' hμ' _ (coordC_reconstructRep R hμ)

/-- **Choice-free existence and uniqueness** for explicitly represented real flows with a supplied
tail modulus. -/
theorem realFlow_point_of_rep {F : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) :
    ∃ x : BaryComplete b, (∀ e, coordC x e = F.fn e) ∧
      ∀ y : BaryComplete b, (∀ e, coordC y e = F.fn e) → y = x :=
  ⟨reconstructRep R μ hμ, coordC_reconstructRep R hμ, reconstructRep_unique R hμ⟩

/-- Rational flows carry canonical explicit representatives (constant Cauchy data). -/
def ratFlowRep (F : RatFlow b) : RealFlowRep F.toRealFlow :=
  ⟨fun e => constSeq (F.fn e), fun _ => rfl⟩

/-- For rational flows, the explicit reconstruction is the Task 32A completion point. -/
theorem reconstructRep_ratFlow (F : RatFlow b) {μ : TreeN → TreeN} (hμ : RatTailMod F μ) :
    reconstructRep (ratFlowRep F) μ (realTailMod_of_ratTailMod F hμ) = ratFlowPoint F μ hμ :=
  reconstructTracked_ratFlow F hμ _

/-- A rational point supported in depth `≤ N` has vanishing realization beyond depth `N`. -/
theorem realize_beyond_zero {q : BaryPt b} {N : TreeN}
    (hvan : ∀ u, ¬ InL u (ballL b N) → q.coef.fn u = 𝟘) {e : Word (Child b)}
    (h : PathLT N (depth e)) : realize q e = 𝟘 := by
  rw [realize_witness q (nodup_ballL N) hvan]
  exact sumL_eq_zero fun u hu => by
    rw [flow_ecoord_zero_of_depth_lt (TreeN.lt_of_le_of_lt ((mem_ballL N u).mp hu) h), mul_zero]

/-! ## Task 32D §12. Comparison of the two routes (proved implications only) -/

/-- Under `ChoiceNN`, the propositional tail condition yields a tracked tail modulus (as a
proposition: some `μ` exists). -/
theorem tailMod_of_choiceNN (hN : TreeR.ChoiceNN) (F : RealFlow b) (hT : RealTailCond F.fn) :
    ∃ μ : TreeN → TreeN, RealTailMod F.fn μ := by
  obtain ⟨μ, hμ⟩ := hN _ hT
  exact ⟨μ, fun k M j hM => (hμ k M j hM).2⟩

/-- **Route B at proposition level**: the mere existence of representation data and of a tail
modulus already gives the completion point (no choice principle: the existentials are eliminated
into a proposition). -/
theorem realFlow_point_of_nonempty_rep (F : RealFlow b) (hR : Nonempty (RealFlowRep F))
    (hμ : ∃ μ : TreeN → TreeN, RealTailMod F.fn μ) :
    ∃ x : BaryComplete b, ∀ e, coordC x e = F.fn e := by
  obtain ⟨R⟩ := hR
  obtain ⟨μ, hμ⟩ := hμ
  exact ⟨reconstructRep R μ hμ, coordC_reconstructRep R hμ⟩

/-- Under `ChoiceNN`, route B needs only the representation data: the tail modulus is then
selected. -/
theorem realFlow_point_of_rep_choiceNN (hN : TreeR.ChoiceNN) (F : RealFlow b)
    (hR : Nonempty (RealFlowRep F)) (hT : RealTailCond F.fn) :
    ∃ x : BaryComplete b, ∀ e, coordC x e = F.fn e :=
  realFlow_point_of_nonempty_rep F hR (tailMod_of_choiceNN hN F hT)

/-- **Representatives from `SequenceLifting`**: the Foundation lifting principle for `TreeN`-indexed
sequences of reals yields explicit edge representatives of every real flow (transported along the
word decoder and the explicit word encoder `encWord`). -/
theorem realFlowRep_of_lifting (hl : TreeR.SequenceLifting QStar) (F : RealFlow b) :
    Nonempty (RealFlowRep F) := by
  obtain ⟨g, hg⟩ := hl (fun n => F.fn (decWord b n))
  exact ⟨⟨fun w => g (encWord w), fun w => by rw [hg, decWord_encWord]⟩⟩

/-- Route B for all tail-controlled real flows under `SequenceLifting` (representatives) and
`ChoiceNN` (tail modulus). -/
theorem realFlow_surj_of_lifting_choiceNN (hl : TreeR.SequenceLifting QStar) (hN : TreeR.ChoiceNN)
    (F : RealFlow b) (hT : RealTailCond F.fn) : ∃ x : BaryComplete b, ∀ e, coordC x e = F.fn e :=
  realFlow_point_of_rep_choiceNN hN F (realFlowRep_of_lifting hl F) hT

namespace Task32DTests

open BaryMetricExamples Task32BTests

/-! ### Decoder controls -/

/-- The code `0` is an invalid (empty, total `0`) list and decodes to the root vertex point, for
every arity. -/
theorem test_decode_zero (b : TreeN) : baryDecode b TreeN.zero = BaryPtE.mk (vertexPt []) := by
  have h0 : ¬ validB (decCoefList b TreeN.zero) = true := fun h =>
    zero_ne_one (show (𝟘 : QStar) = 𝟙 from eq_one_of_eqOneB (Bool.and_eq_true_iff.mp h).2)
  unfold baryDecode
  rw [ptOfCode_of_invalid h0]

/-- `b = 0`: every word code decodes to the root word (arity zero has no child address). -/
theorem test_b0_word (n : TreeN) : decWord TreeN.zero n = [] := word_zero _

/-- `b = 0`: there is no child address, so every child code is invalid. -/
theorem test_b0_child (i : TreeN) : decChild TreeN.zero i = none := by
  unfold decChild
  rw [dite_eq_right (TreeN.not_lt_zero i)]

/-- `b = 1`: the depth-two chain word is decoded from the code `3`. -/
theorem test_b1_word : decWord TreeN.one (succ (succ (succ TreeN.zero))) = [u1, u1] := rfl

/-- `b = 2`: the depth-two vertex `[d0, d1]` (child `0` of child `1`) is decoded from the code `6`. -/
theorem test_b2_word :
    decWord TreeN.two (succ (succ (succ (succ (succ (succ TreeN.zero)))))) = [d0, d1] := rfl

/-- `b = 4`: the depth-two vertex `[h0, h1]` is decoded from the code `6`. -/
theorem test_b4_word :
    decWord four (succ (succ (succ (succ (succ (succ TreeN.zero)))))) = [h0, h1] := rfl

/-- `b = 4`: child codes beyond the arity are rejected. -/
theorem test_b4_child_reject : decChild four four = none := by
  unfold decChild
  rw [dite_eq_right (TreeN.lt_irrefl four)]

/-- The explicit word encoder inverts the decoder on the depth-two vertex `[h0, h1]` (`b = 4`). -/
theorem test_b4_encode_word : decWord four (encWord [h0, h1]) = [h0, h1] := decWord_encWord _

/-- The root word is the code `0`. -/
theorem test_root_word (b : TreeN) : decWord b TreeN.zero = [] := rfl

/-- The rational `1/2` is decoded from some code (rational coding is surjective). -/
theorem test_decode_half : ∃ n, decQ n = eps TreeN.one := decQ_surj _

/-! ### Rational barycentric points and their codes -/

/-- `b = 2`: the point with two positive coefficients `1/2, 1/2` has a valid canonical code list and
is decoded from some code. -/
theorem test_b2_split_code : validB (codeList splitB2) = true ∧
    ∃ n, baryDecode TreeN.two n = BaryPtE.mk splitB2 :=
  ⟨validB_codeList splitB2, baryDecode_surj _⟩

/-- `b = 4`: a code list with three positive coefficients `1/4, 1/4, 1/2` at `[h0]`, `[h1]` and the
root. -/
def threeList : List (Word (Child four) × QStar) :=
  [([h0], eps TreeN.two), ([h1], eps TreeN.two), ([], eps TreeN.one)]

theorem threeList_total : total (codeFinPot threeList) = 𝟙 := by
  show eps TreeN.two + (eps TreeN.two + (eps TreeN.one + 𝟘)) = 𝟙
  rw [add_zero, ← add_assoc, eps_succ_add]
  exact (eps_succ_add TreeN.zero).trans eps_zero

theorem threeList_valid : validB threeList = true := by
  unfold validB
  rw [threeList_total, eqOneB_one]
  show (decide (𝟘 ≤ eps (K := QStar) TreeN.two) && (decide (𝟘 ≤ eps (K := QStar) TreeN.two) &&
    (decide (𝟘 ≤ eps (K := QStar) TreeN.one) && true)) && true) = true
  rw [decide_eq_true (eps_nonneg (K := QStar) TreeN.two), decide_eq_true (eps_nonneg (K := QStar) TreeN.one)]
  rfl

/-- `b = 4`: the decoded point has the three positive coefficients. -/
theorem test_b4_three_coefs :
    (ptOfCode threeList).coef.fn [h0] = eps TreeN.two ∧ (ptOfCode threeList).coef.fn [h1] = eps TreeN.two ∧
      (ptOfCode threeList).coef.fn [] = eps TreeN.one ∧
      𝟘 < eps (K := QStar) TreeN.two ∧ 𝟘 < eps (K := QStar) TreeN.one := by
  rw [ptOfCode_coef_of_valid threeList_valid]
  exact ⟨rfl, rfl, rfl, eps_pos _, eps_pos _⟩

/-- `b = 4`: the three-coefficient point is decoded from some `TreeN` code. -/
theorem test_b4_three_decoded : ∃ n, baryDecode four n = BaryPtE.mk (ptOfCode threeList) :=
  baryDecode_surj _

/-- `b = 2`: the root vertex with a redundant support witness `[[], [d0]]`. -/
def rootWide : BaryPt TreeN.two where
  coef := ⟨pt [], [[], [d0]], fun x hx => pt_ne (fun e => hx (Or.inl e))⟩
  nonneg := fun v => pt_nonneg _ v
  total_one := by
    show pt ([] : Word (Child TreeN.two)) [] + (pt [] [d0] + 𝟘) = 𝟙
    rw [pt_self, pt_ne (a := ([] : Word (Child TreeN.two))) (x := [d0]) (fun e => nomatch e), add_zero,
      add_zero]

/-- **Extensional equality for different support witnesses**: the two structures have different
canonical code lists but are the same extensional point, and both are decoded from codes. -/
theorem test_b2_support_witness :
    codeList rootWide ≠ codeList (vertexPt []) ∧ BaryPtE.mk rootWide = BaryPtE.mk (vertexPt []) ∧
      (∃ n, baryDecode TreeN.two n = BaryPtE.mk rootWide) := by
  refine ⟨fun h => ?_, Quot.sound fun _ => rfl, baryDecode_surj _⟩
  have h2 := congrArg (fun l => mapL Prod.fst l) h
  exact nomatch h2

/-! ### Generic choice reduction applied to nontrivial predicates -/

/-- The word `d0 d0 ⋯ d0` of depth `k`. -/
def chainWord (k : TreeN) : Word (Child TreeN.two) := mapL (fun _ => d0) k

theorem depth_chainWord : (k : TreeN) → depth (chainWord k) = k
  | [] => rfl
  | c :: k => by
    show succ (depth (chainWord k)) = c :: k
    rw [depth_chainWord k]
    cases c
    rfl

/-- The generic reduction, applied through the word decoder to the predicate "`w` has depth `k`". -/
theorem test_choice_words (hN : TreeR.ChoiceNN) :
    ∃ f : TreeN → Word (Child TreeN.two), ∀ k, depth (f k) = k :=
  choice_of_decoder hN (decWord TreeN.two) decWord_surj (fun k w => depth w = k) fun k => ⟨chainWord k, depth_chainWord k⟩

/-- The barycentric reduction applied to the uniform approximation predicate of a real flow. -/
theorem test_choice_approx (hN : TreeR.ChoiceNN) (F : RealFlow four) (hT : RealTailCond F.fn) :
    ∃ a : TreeN → BaryPtE four, TrackedRealApprox F.fn a :=
  tracked_exists_of_choiceNN hN F hT

/-- `ChoiceNN → BaryChoice b` at the arities `0, 1, 2, 4`. -/
theorem test_baryChoice_arities (hN : TreeR.ChoiceNN) :
    BaryChoice TreeN.zero ∧ BaryChoice TreeN.one ∧ BaryChoice TreeN.two ∧ BaryChoice four :=
  ⟨baryChoice_of_choiceNN hN, baryChoice_of_choiceNN hN, baryChoice_of_choiceNN hN,
    baryChoice_of_choiceNN hN⟩

/-- `b = 1`: under `ChoiceNN`, every tail-controlled real flow is a completed coordinate family. -/
theorem test_b1_surj (hN : TreeR.ChoiceNN) (F : RealFlow TreeN.one) (hT : RealTailCond F.fn) :
    ∃ x : BaryComplete TreeN.one, ∀ e, coordC x e = F.fn e :=
  realFlow_surj_of_choiceNN hN F hT

/-! ### Explicit approximation of the infinite geometric flow (`b = 4`) -/

/-- The represented geometric flow. -/
abbrev geoR : RealFlow four := (geoFlow h0).toRealFlow

theorem geoR_tail : RealTailMod geoR.fn (fun k => k) := realTailMod_of_ratTailMod _ (geo_tailMod h0)

/-- Preserved total mass one of the explicit rational approximation at every precision. -/
theorem test_geo_mass (k : TreeN) :
    sumL (ballL four (succ k)) (repApproxSeq (ratFlowRep (geoFlow h0)) (fun k => k) k).coef.fn = 𝟙 :=
  repApproxPt_total _ _ _

/-- Nonnegative coefficients of the explicit rational approximation. -/
theorem test_geo_nonneg (k : TreeN) (v : Word (Child four)) :
    𝟘 ≤ (repApproxSeq (ratFlowRep (geoFlow h0)) (fun k => k) k).coef.fn v :=
  (repApproxSeq (ratFlowRep (geoFlow h0)) (fun k => k) k).nonneg v

/-- **A nonzero `L¹` error**: at precision `0` the explicit approximation is truncated at depth `1`,
so its error on the edge `[h0, h0]` is exactly the flow `1/4` there; the uniform bound is `1`. -/
theorem test_geo_error :
    approxErr geoR.fn (repTracked (ratFlowRep (geoFlow h0)) (fun k => k) TreeN.zero) [[h0, h0]] =
        TreeR.ofQ (eps TreeN.two) ∧
      approxErr geoR.fn (repTracked (ratFlowRep (geoFlow h0)) (fun k => k) TreeN.zero) [[h0, h0]] ≤
        TreeR.ofQ (eps TreeN.zero) := by
  have hz : realize (repApproxSeq (ratFlowRep (geoFlow h0)) (fun k => k) TreeN.zero) [h0, h0] = 𝟘 :=
    realize_beyond_zero (repApproxPt_vanish _ _ _) (TreeN.lt_succ_self _)
  have hv : geoR.fn [h0, h0] = TreeR.ofQ (eps TreeN.two) := by
    rw [← test_b4_geo_first_second.2]
    exact (coordC_ratFlowPoint _ _ _ _).symm
  have he : approxErr geoR.fn (repTracked (ratFlowRep (geoFlow h0)) (fun k => k) TreeN.zero) [[h0, h0]] =
      TreeR.ofQ (eps TreeN.two) := by
    show absR (geoR.fn [h0, h0] +
      -TreeR.ofQ (realize (repApproxSeq (ratFlowRep (geoFlow h0)) (fun k => k) TreeN.zero) [h0, h0])) + 𝟘 = _
    rw [hz, hv, TreeR.ofQ_zero, neg_zero, add_zero, add_zero,
      absR_of_nonneg (TreeR.ofQ_le_ofQ (eps_nonneg _))]
  exact ⟨he, trackedRealApprox_rep (ratFlowRep (geoFlow h0)) geoR_tail TreeN.zero [[h0, h0]]
    ⟨fun h => h.elim, trivial⟩⟩

/-- The error is strictly positive. -/
theorem test_geo_error_pos : 𝟘 < eps (K := QStar) TreeN.two := eps_pos _

/-- **Reconstruction of the established rational infinite-support example** through the explicit
route: it is the geometric point of Task 32A. -/
theorem test_geo_reconstruct :
    reconstructRep (ratFlowRep (geoFlow h0)) (fun k => k) geoR_tail = geoPoint h0 :=
  reconstructRep_ratFlow _ _

/-- Exact first coordinate `1/2` recovered by the explicit reconstruction. -/
theorem test_geo_coord :
    coordC (reconstructRep (ratFlowRep (geoFlow h0)) (fun k => k) geoR_tail) [h0] =
      TreeR.ofQ (eps TreeN.one) := by
  rw [test_geo_reconstruct]
  exact test_b4_geo_first_second.1

/-- `b = 2`: the explicit reconstruction of the finite split flow is its embedded point. -/
theorem test_b2_split_reconstruct (μ : TreeN → TreeN)
    (F : RealFlow TreeN.two) (hF : F.fn = fun e => TreeR.ofQ (realizeE (BaryPtE.mk splitB2) e))
    (R : RealFlowRep F) (hμF : RealTailMod F.fn μ) :
    reconstructRep R μ hμF = embedBary (BaryPtE.mk splitB2) :=
  (reconstructRep_unique R hμF _ fun e => by rw [coordC_embed, hF]).symm

end Task32DTests

/-! ## Task 32E §A. The canonical coordinate map into summable real flows -/

/-- **The canonical coordinate map** `BaryComplete b → SummableRealFlow b`: the independent real flow
`flowOfC x` of the edge coordinates, with the tail condition `realTailCond_coordC x`. -/
def toSummableFlow (x : BaryComplete b) : SummableRealFlow b :=
  ⟨flowOfC x, realTailCond_coordC x⟩

/-- **A2.** The underlying coordinate function is exactly `coordC x`. -/
theorem toSummableFlow_fn (x : BaryComplete b) (e : Word (Child b)) :
    (toSummableFlow x).val.fn e = coordC x e := rfl

/-- The underlying real flow is the Task 32C flow `flowOfC x`. -/
theorem toSummableFlow_val (x : BaryComplete b) : (toSummableFlow x).val = flowOfC x := rfl

/-- **A1. Well-definedness**: the image carries the vanishing-tail condition. -/
theorem toSummableFlow_tail (x : BaryComplete b) : RealTailCond (toSummableFlow x).val.fn :=
  (toSummableFlow x).property

/-- **A3 / M3. Unconditional injectivity** (from `coordC_injective`). -/
theorem toSummableFlow_injective : Function.Injective (toSummableFlow (b := b)) := fun _ _ h =>
  coordC_injective fun e => congrArg (fun F : SummableRealFlow b => F.val.fn e) h

theorem toSummableFlow_eq_iff (x y : BaryComplete b) : toSummableFlow x = toSummableFlow y ↔ x = y :=
  ⟨fun h => toSummableFlow_injective h, fun h => by rw [h]⟩

/-- **A4. Zero arity**: for `b = 0` every completion point is sent to the zero edge flow. -/
theorem toSummableFlow_zero_arity (x : BaryComplete TreeN.zero) (e : Word (Child TreeN.zero)) :
    (toSummableFlow x).val.fn e = 𝟘 := by
  rw [word_zero e]
  exact (toSummableFlow x).val.root_zero

/-- For `b = 0` the completion has at most one point (through injectivity of the coordinate map). -/
theorem baryComplete_zero_arity_eq (x y : BaryComplete TreeN.zero) : x = y :=
  toSummableFlow_injective (summableRealFlow_ext (funext fun e => by
    rw [toSummableFlow_zero_arity, toSummableFlow_zero_arity]))

/-- **A5. Embedded rational barycentric points** are sent to their rational edge coordinates. -/
theorem toSummableFlow_embed (p : BaryPtE b) (e : Word (Child b)) :
    (toSummableFlow (embedBary p)).val.fn e = TreeR.ofQ (realizeE p e) :=
  coordC_embed p e

/-- Completion points of tail-controlled rational flows are sent to the rational flow. -/
theorem toSummableFlow_ratFlowPoint (F : RatFlow b) (μ : TreeN → TreeN) (h : RatTailMod F μ) :
    (toSummableFlow (ratFlowPoint F μ h)).val = F.toRealFlow :=
  realFlow_ext (funext fun e => coordC_ratFlowPoint F μ h e)

/-! ## Task 32E §B. Finite flow distances of completion points -/

/-- **D6. Compatibility with `coordDistN`.** -/
theorem flowDistN_coordC (x y : BaryComplete b) (N : TreeN) :
    FlowDistN (coordC x) (coordC y) N = coordDistN x y N := rfl

/-! ## Task 32E §C. The principal isometry theorem -/

/-- **M7. The completed distance is the intrinsic `L¹` distance of the edge coordinates**
(no choice principle). -/
theorem completedDist_flowL1 (x y : BaryComplete b) :
    FlowL1Distance (coordC x) (coordC y) (completedDist x y) :=
  ⟨fun N => coordDistN_le x y N, fun k => completedDist_le_coordDistN x y k⟩

/-- **M8. Exact characterization of the completed distance.** -/
theorem flowL1Distance_coordC_iff (x y : BaryComplete b) (r : TreeR QStar) :
    FlowL1Distance (coordC x) (coordC y) r ↔ r = completedDist x y :=
  ⟨fun h => flowL1Distance_unique h (completedDist_flowL1 x y),
    fun h => by rw [h]; exact completedDist_flowL1 x y⟩

/-- The isometry statement on the summable-flow carrier. -/
theorem toSummableFlow_flowL1 (x y : BaryComplete b) :
    FlowL1Distance (toSummableFlow x).val.fn (toSummableFlow y).val.fn (completedDist x y) :=
  completedDist_flowL1 x y

theorem toSummableFlow_flowL1_iff (x y : BaryComplete b) (r : TreeR QStar) :
    FlowL1Distance (toSummableFlow x).val.fn (toSummableFlow y).val.fn r ↔ r = completedDist x y :=
  flowL1Distance_coordC_iff x y r

/-- On embedded rational points the intrinsic `L¹` distance is the rational distance `bdistE`. -/
theorem flowL1Distance_embed (p q : BaryPtE b) :
    FlowL1Distance (coordC (embedBary p)) (coordC (embedBary q)) (TreeR.ofQ (bdistE p q)) := by
  rw [← completedDist_embed]
  exact completedDist_flowL1 _ _

/-- Zero completed distance is equality of all edge coordinates, through the `L¹` relation. -/
theorem completedDist_eq_zero_iff_flow (x y : BaryComplete b) :
    completedDist x y = 𝟘 ↔ ∀ e, coordC x e = coordC y e :=
  ⟨fun h => by
      have hz := completedDist_flowL1 x y
      rw [h] at hz
      intro e
      cases e with
      | nil => rw [flow_coordC_root, flow_coordC_root]
      | cons c w => exact flowL1Distance_zero_coord hz c w,
    fun h => ((flowL1Distance_coordC_iff x y 𝟘).mp (flowL1Distance_of_eq h)).symm⟩

/-! ## Task 32E §D. `ChoiceNN`-conditional bijectivity and isometric characterization -/

/-- **M9 (surjectivity). Under `ChoiceNN`** every summable real flow is the coordinate flow of a
completion point (a proposition: no inverse function is selected). -/
theorem toSummableFlow_surj_of_choiceNN (hN : TreeR.ChoiceNN) :
    Function.Surjective (toSummableFlow (b := b)) := fun F => by
  obtain ⟨x, hx⟩ := realFlow_surj_of_choiceNN hN F.val F.property
  exact ⟨x, summableRealFlow_ext (funext hx)⟩

/-- **M9. Conditional bijectivity** of the canonical coordinate map (proposition level). -/
theorem toSummableFlow_bijective_of_choiceNN (hN : TreeR.ChoiceNN) :
    BijectiveMap (toSummableFlow (b := b)) :=
  ⟨toSummableFlow_injective, toSummableFlow_surj_of_choiceNN hN⟩

/-- **M10. Conditional existence and uniqueness of the intrinsic distance** for arbitrary summable
real flows. -/
theorem summableFlow_dist_exists_unique_of_choiceNN (hN : TreeR.ChoiceNN) (F G : SummableRealFlow b) :
    ∃ r : TreeR QStar, FlowL1Distance F.val.fn G.val.fn r ∧
      ∀ s, FlowL1Distance F.val.fn G.val.fn s → s = r := by
  obtain ⟨x, rfl⟩ := toSummableFlow_surj_of_choiceNN hN F
  obtain ⟨y, rfl⟩ := toSummableFlow_surj_of_choiceNN hN G
  exact ⟨completedDist x y, toSummableFlow_flowL1 x y,
    fun s hs => (toSummableFlow_flowL1_iff x y s).mp hs⟩

/-- Under `ChoiceNN`, the intrinsic distance of two summable flows is the completed distance of any
(hence of the unique) pair of preimages. -/
theorem summableFlow_dist_iff_of_choiceNN (hN : TreeR.ChoiceNN) (F G : SummableRealFlow b)
    (r : TreeR QStar) :
    FlowL1Distance F.val.fn G.val.fn r ↔
      ∃ x y : BaryComplete b, toSummableFlow x = F ∧ toSummableFlow y = G ∧ r = completedDist x y := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := toSummableFlow_surj_of_choiceNN hN F
    obtain ⟨y, rfl⟩ := toSummableFlow_surj_of_choiceNN hN G
    exact ⟨x, y, rfl, rfl, (toSummableFlow_flowL1_iff x y r).mp h⟩
  · intro ⟨x, y, hx, hy, hr⟩
    rw [← hx, ← hy, hr]
    exact toSummableFlow_flowL1 x y

/-- **The conditional isometric characterization** (Task 32E main theorem): under `ChoiceNN`, the
canonical coordinate map is a bijection onto the independent summable real flows, it carries the
completed distance to the intrinsic `L¹` distance, and that distance exists uniquely for every pair
of summable real flows.  All three parts are propositions; no inverse function is constructed. -/
theorem isometric_characterization_of_choiceNN (hN : TreeR.ChoiceNN) :
    BijectiveMap (toSummableFlow (b := b)) ∧
      (∀ x y : BaryComplete b,
        FlowL1Distance (toSummableFlow x).val.fn (toSummableFlow y).val.fn (completedDist x y)) ∧
      ∀ F G : SummableRealFlow b, ∃ r : TreeR QStar, FlowL1Distance F.val.fn G.val.fn r ∧
        ∀ s, FlowL1Distance F.val.fn G.val.fn s → s = r :=
  ⟨toSummableFlow_bijective_of_choiceNN hN, toSummableFlow_flowL1,
    summableFlow_dist_exists_unique_of_choiceNN hN⟩

/-! ## Task 32E §E. Choice-free isometry for explicitly represented flows -/

/-- The reconstruction of an explicitly represented flow is sent back to that flow. -/
theorem toSummableFlow_reconstructRep {F : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) : (toSummableFlow (reconstructRep R μ hμ)).val = F :=
  realFlow_ext (funext (coordC_reconstructRep R hμ))

/-- **S1. Choice-free isometry for represented flows**: the completed distance of the two explicit
reconstructions is the intrinsic `L¹` distance of the given flows. -/
theorem reconstructRep_flowL1 {F G : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) (R' : RealFlowRep G) {ν : TreeN → TreeN} (hν : RealTailMod G.fn ν) :
    FlowL1Distance F.fn G.fn (completedDist (reconstructRep R μ hμ) (reconstructRep R' ν hν)) := by
  have h := completedDist_flowL1 (reconstructRep R μ hμ) (reconstructRep R' ν hν)
  rw [funext (coordC_reconstructRep R hμ), funext (coordC_reconstructRep R' hν)] at h
  exact h

/-- Exact choice-free distance characterization for represented flows. -/
theorem reconstructRep_flowL1_iff {F G : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) (R' : RealFlowRep G) {ν : TreeN → TreeN} (hν : RealTailMod G.fn ν)
    (r : TreeR QStar) :
    FlowL1Distance F.fn G.fn r ↔ r = completedDist (reconstructRep R μ hμ) (reconstructRep R' ν hν) :=
  ⟨fun h => flowL1Distance_unique h (reconstructRep_flowL1 R hμ R' hν),
    fun h => by rw [h]; exact reconstructRep_flowL1 R hμ R' hν⟩

/-- The reconstruction against an arbitrary completion point. -/
theorem reconstructRep_flowL1_point {F : RealFlow b} (R : RealFlowRep F) {μ : TreeN → TreeN}
    (hμ : RealTailMod F.fn μ) (y : BaryComplete b) :
    FlowL1Distance F.fn (coordC y) (completedDist (reconstructRep R μ hμ) y) := by
  have h := completedDist_flowL1 (reconstructRep R μ hμ) y
  rw [funext (coordC_reconstructRep R hμ)] at h
  exact h

/-! ## Task 32E §F. An explicit metric function on the tracked flow carrier (S3) -/

/-- **Tracked summable real flows**: a real flow with supplied edge representatives and a supplied
tail modulus (all data, no choice principle). -/
structure TrackedSummableFlow (b : TreeN) where
  flow : RealFlow b
  rep : RealFlowRep flow
  tailMod : TreeN → TreeN
  isTailMod : RealTailMod flow.fn tailMod

/-- The underlying summable real flow. -/
def TrackedSummableFlow.toSummable (T : TrackedSummableFlow b) : SummableRealFlow b :=
  ⟨T.flow, realTailCond_of_mod T.flow T.isTailMod⟩

/-- The explicitly reconstructed completion point of a tracked flow. -/
def TrackedSummableFlow.point (T : TrackedSummableFlow b) : BaryComplete b :=
  reconstructRep T.rep T.tailMod T.isTailMod

/-- **The explicit metric function** on tracked flows (a `Type`-level function, computed through the
explicit reconstruction). -/
def trackedFlowDist (T U : TrackedSummableFlow b) : TreeR QStar :=
  completedDist T.point U.point

theorem toSummableFlow_point (T : TrackedSummableFlow b) : toSummableFlow T.point = T.toSummable :=
  summableRealFlow_ext (funext (coordC_reconstructRep T.rep T.isTailMod))

/-- The explicit metric function is the intrinsic `L¹` distance. -/
theorem trackedFlowDist_flowL1 (T U : TrackedSummableFlow b) :
    FlowL1Distance T.flow.fn U.flow.fn (trackedFlowDist T U) :=
  reconstructRep_flowL1 T.rep T.isTailMod U.rep U.isTailMod

theorem trackedFlowDist_iff (T U : TrackedSummableFlow b) (r : TreeR QStar) :
    FlowL1Distance T.flow.fn U.flow.fn r ↔ r = trackedFlowDist T U :=
  reconstructRep_flowL1_iff T.rep T.isTailMod U.rep U.isTailMod r

/-- The tracked distance depends only on the underlying flows (not on representatives or moduli). -/
theorem trackedFlowDist_indep {T T' U U' : TrackedSummableFlow b} (hT : T.flow.fn = T'.flow.fn)
    (hU : U.flow.fn = U'.flow.fn) : trackedFlowDist T U = trackedFlowDist T' U' := by
  have h := trackedFlowDist_flowL1 T U
  rw [hT, hU] at h
  exact (trackedFlowDist_iff T' U' _).mp h

theorem trackedFlowDist_nonneg (T U : TrackedSummableFlow b) : 𝟘 ≤ trackedFlowDist T U :=
  completedDist_nonneg _ _

theorem trackedFlowDist_symm (T U : TrackedSummableFlow b) : trackedFlowDist T U = trackedFlowDist U T :=
  completedDist_symm _ _

theorem trackedFlowDist_self (T : TrackedSummableFlow b) : trackedFlowDist T T = 𝟘 :=
  completedDist_self _

theorem trackedFlowDist_triangle (T U V : TrackedSummableFlow b) :
    trackedFlowDist T V ≤ trackedFlowDist T U + trackedFlowDist U V :=
  completedDist_triangle _ _ _

/-- Zero tracked distance is equality of the underlying edge flows. -/
theorem trackedFlowDist_eq_zero_iff (T U : TrackedSummableFlow b) :
    trackedFlowDist T U = 𝟘 ↔ T.flow.fn = U.flow.fn := by
  unfold trackedFlowDist
  rw [completedDist_eq_zero_iff_flow]
  constructor
  · intro h
    funext e
    rw [← coordC_reconstructRep T.rep T.isTailMod e, ← coordC_reconstructRep U.rep U.isTailMod e]
    exact h e
  · intro h e
    unfold TrackedSummableFlow.point
    rw [coordC_reconstructRep, coordC_reconstructRep, h]

namespace Task32ETests

open BaryMetricExamples Task32BTests Task32DTests

/-! ### `b = 0` -/

/-- `b = 0`: every completed point is sent to the zero edge flow. -/
theorem test_b0_zero_flow (x : BaryComplete TreeN.zero) :
    (toSummableFlow x).val.fn = fun _ => 𝟘 :=
  funext (toSummableFlow_zero_arity x)

/-- `b = 0`: the completed point is unique. -/
theorem test_b0_unique (x y : BaryComplete TreeN.zero) : x = y := baryComplete_zero_arity_eq x y

/-- `b = 0`: the intrinsic distance of the point to itself is exactly `0`. -/
theorem test_b0_self_dist (x : BaryComplete TreeN.zero) (r : TreeR QStar) :
    FlowL1Distance (toSummableFlow x).val.fn (toSummableFlow x).val.fn r ↔ r = 𝟘 := by
  rw [toSummableFlow_flowL1_iff, completedDist_self]

/-! ### `b = 1`, `b = 2`, `b = 4`: vertices -/

/-- `b = 1`: the root and its child are at intrinsic coordinate `L¹` distance exactly `1`. -/
theorem test_b1_root_child_dist (r : TreeR QStar) :
    FlowL1Distance (coordC (embedBary (BaryPtE.mk (vertexPt ([] : Word (Child TreeN.one))))))
      (coordC (embedBary (BaryPtE.mk (vertexPt [u1])))) r ↔ r = 𝟙 := by
  rw [flowL1Distance_coordC_iff, completedDist_embed, bdistE_mk, test_b1_root_child]
  exact Iff.rfl

/-- `b = 2`: two distinct root children are at intrinsic coordinate `L¹` distance exactly `2`. -/
theorem test_b2_siblings_dist (r : TreeR QStar) :
    FlowL1Distance (coordC (embedBary (BaryPtE.mk (vertexPt [d0]))))
      (coordC (embedBary (BaryPtE.mk (vertexPt [d1])))) r ↔ r = 𝟙 + 𝟙 := by
  rw [flowL1Distance_coordC_iff, completedDist_embed, bdistE_mk, test_b2_siblings, TreeR.ofQ_add]
  exact Iff.rfl

/-- `b = 2`: the finite partial distance at depth `1` already attains the value `2` (one-edge
lower bounds on the two first-level edges, each of size `1`). -/
theorem test_b2_siblings_partial :
    TreeR.ofQ 𝟙 ≤ FlowDistN (coordC (embedBary (BaryPtE.mk (vertexPt [d0]))))
      (coordC (embedBary (BaryPtE.mk (vertexPt [d1])))) (depth [d0]) := by
  have h := absR_le_flowDistN (coordC (embedBary (BaryPtE.mk (vertexPt [d0]))))
    (coordC (embedBary (BaryPtE.mk (vertexPt [d1])))) d0 []
  rw [coordC_embed, coordC_embed, realizeE_mk, realizeE_mk, realize_vertex, realize_vertex, xcoord_fn,
    xcoord_fn, ecoord_mem (u := [d0]) (e := [d0]) (Or.inl rfl),
    ecoord_not_mem (u := [d1]) (e := [d0]) (fun h => by
      cases h with
      | inl e => exact d0_ne_d1 (List.cons.inj e).1
      | inr h => exact h.elim), TreeR.ofQ_zero, neg_zero, add_zero,
    absR_of_nonneg (TreeR.ofQ_le_ofQ zero_le_one)] at h
  exact h

/-- `b = 4`: two distinct root children are at intrinsic coordinate `L¹` distance exactly `2`. -/
theorem test_b4_siblings_dist (r : TreeR QStar) :
    FlowL1Distance (coordC (embedBary (BaryPtE.mk (vertexPt [h0]))))
      (coordC (embedBary (BaryPtE.mk (vertexPt [h1])))) r ↔ r = 𝟙 + 𝟙 := by
  rw [flowL1Distance_coordC_iff, completedDist_embed, bdistE_mk, test_b4_siblings, TreeR.ofQ_add]
  exact Iff.rfl

/-! ### `b = 4`: a genuine rational mixture -/

theorem mixB4c_realize_h0 : realize mixB4c [h0] = 𝟙 := by
  unfold mixB4c
  rw [realize_mix, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn,
    ecoord_mem (u := [h0]) (e := [h0]) (Or.inl rfl),
    ecoord_mem (u := [h1, h0]) (e := [h0]) (Or.inr (Or.inl rfl)), mul_one, mul_one, half_complement']
  exact (eps_succ_add TreeN.zero).trans eps_zero

theorem mixB4c_realize_h1h0 : realize mixB4c [h1, h0] = eps TreeN.one := by
  unfold mixB4c
  rw [realize_mix, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn,
    ecoord_not_mem (u := [h0]) (e := [h1, h0]) (fun h => by
      cases h with
      | inl e => exact nomatch (List.cons.inj e).2
      | inr h => exact h.elim),
    ecoord_mem (u := [h1, h0]) (e := [h1, h0]) (Or.inl rfl), mul_zero, mul_one, zero_add]

/-- `b = 4`: the rational distance of `½ δ_[h0] + ½ δ_[h1,h0]` from the vertex `[h0]` is `1/2`. -/
theorem test_b4_mix_bdist : bdist mixB4c (vertexPt [h0]) = eps TreeN.one := by
  have hl : NodupL [[h0], [h1, h0]] :=
    ⟨fun h => by
      cases h with
      | inl e => exact nomatch (List.cons.inj e).2
      | inr h => exact h.elim, ⟨fun h => h.elim, trivial⟩⟩
  have hv : ∀ e : Word (Child four), ¬ InL e [[h0], [h1, h0]] → ¬ InL e (sufs [h1, h0]) :=
    fun e he hs => he (by
      cases hs with
      | inl h => exact Or.inr (Or.inl h)
      | inr h => cases h with
        | inl h => exact Or.inl h
        | inr h => exact h.elim)
  have hv0 : ∀ e : Word (Child four), ¬ InL e [[h0], [h1, h0]] → ¬ InL e (sufs [h0]) :=
    fun e he hs => he (by
      cases hs with
      | inl h => exact Or.inl h
      | inr h => exact h.elim)
  rw [bdist_witness mixB4c (vertexPt [h0]) hl
    (fun e he => by
      unfold mixB4c
      rw [realize_mix, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn, ecoord_not_mem (hv0 e he),
        ecoord_not_mem (hv e he), mul_zero, mul_zero, add_zero])
    (fun e he => by rw [realize_vertex, xcoord_fn, ecoord_not_mem (hv0 e he)])]
  show abs (realize mixB4c [h0] + -realize (vertexPt [h0]) [h0]) +
    (abs (realize mixB4c [h1, h0] + -realize (vertexPt [h0]) [h1, h0]) + 𝟘) = eps TreeN.one
  rw [mixB4c_realize_h0, mixB4c_realize_h1h0, realize_vertex, realize_vertex, xcoord_fn, xcoord_fn,
    ecoord_mem (u := [h0]) (e := [h0]) (Or.inl rfl),
    ecoord_not_mem (u := [h0]) (e := [h1, h0]) (fun h => by
      cases h with
      | inl e => exact nomatch (List.cons.inj e).2
      | inr h => exact h.elim),
    add_neg_cancel, abs_zero, zero_add, neg_zero, add_zero, add_zero,
    abs_of_zero_le (eps_nonneg _)]

/-- `b = 4`: the mixture and the vertex `[h0]` are at intrinsic `L¹` distance exactly `1/2`. -/
theorem test_b4_mix_dist (r : TreeR QStar) :
    FlowL1Distance (coordC (embedBary (BaryPtE.mk mixB4c))) (coordC (embedBary (BaryPtE.mk (vertexPt [h0]))))
      r ↔ r = TreeR.ofQ (eps TreeN.one) := by
  rw [flowL1Distance_coordC_iff, completedDist_embed, bdistE_mk, test_b4_mix_bdist]

/-! ### The infinite rational geometric flow (`b = 4`) -/

/-- The geometric point is sent to the geometric rational flow. -/
theorem test_geo_flow : (toSummableFlow (geoPoint h0)).val = (geoFlow h0).toRealFlow :=
  toSummableFlow_ratFlowPoint _ _ _

/-- The geometric point is at intrinsic distance at least `1/2` from the root vertex (the first
edge term), and that distance is the completed distance. -/
theorem test_geo_root_dist :
    FlowL1Distance (coordC (geoPoint h0)) (coordC (embedBary (BaryPtE.mk (vertexPt []))))
        (completedDist (geoPoint h0) (embedBary (BaryPtE.mk (vertexPt [])))) ∧
      TreeR.ofQ (eps TreeN.one) ≤ completedDist (geoPoint h0) (embedBary (BaryPtE.mk (vertexPt []))) := by
  refine ⟨completedDist_flowL1 _ _, ?_⟩
  have h := absR_le_of_flowL1Distance (completedDist_flowL1 (geoPoint h0)
    (embedBary (BaryPtE.mk (vertexPt [])))) h0 []
  rw [test_b4_geo_first_second.1, coordC_embed, realizeE_mk, flow_realize_root, TreeR.ofQ_zero,
    neg_zero, add_zero, absR_of_nonneg (TreeR.ofQ_le_ofQ (eps_nonneg _))] at h
  exact h

/-- Choice-free represented-flow route on the geometric flow: the intrinsic distance of the
represented geometric flow to itself is exactly `0`. -/
theorem test_geo_rep_self (r : TreeR QStar) :
    FlowL1Distance geoR.fn geoR.fn r ↔ r = 𝟘 := by
  rw [reconstructRep_flowL1_iff (ratFlowRep (geoFlow h0)) geoR_tail (ratFlowRep (geoFlow h0)) geoR_tail,
    completedDist_self]

/-! ### The nonsummable ray flow -/

/-- The unit ray flow is not the coordinate function of any summable real flow. -/
theorem test_ray_not_summable (c : Child four) :
    ¬ ∃ F : SummableRealFlow four, F.val.fn = (rayFlow c).toRealFlow.fn := fun ⟨F, hF⟩ =>
  not_realTailCond_rayFlow c (hF ▸ F.property)

/-! ### Conditional controls -/

/-- `b = 1`: under `ChoiceNN`, every summable real flow has a unique intrinsic distance from the
image of the root vertex. -/
theorem test_b1_dist_choiceNN (hN : TreeR.ChoiceNN) (F : SummableRealFlow TreeN.one) :
    ∃ r : TreeR QStar, FlowL1Distance F.val.fn
        (toSummableFlow (embedBary (BaryPtE.mk (vertexPt ([] : Word (Child TreeN.one)))))).val.fn r ∧
      ∀ s, FlowL1Distance F.val.fn
        (toSummableFlow (embedBary (BaryPtE.mk (vertexPt ([] : Word (Child TreeN.one)))))).val.fn s → s = r :=
  summableFlow_dist_exists_unique_of_choiceNN hN F _

/-- Bijectivity under `ChoiceNN` at the arities `0, 1, 2, 4`. -/
theorem test_bijective_arities (hN : TreeR.ChoiceNN) :
    BijectiveMap (toSummableFlow (b := TreeN.zero)) ∧
      BijectiveMap (toSummableFlow (b := TreeN.one)) ∧
      BijectiveMap (toSummableFlow (b := TreeN.two)) ∧
      BijectiveMap (toSummableFlow (b := four)) :=
  ⟨toSummableFlow_bijective_of_choiceNN hN, toSummableFlow_bijective_of_choiceNN hN,
    toSummableFlow_bijective_of_choiceNN hN, toSummableFlow_bijective_of_choiceNN hN⟩

end Task32ETests

/-! ## Task 33 §Z. Zero-arity control for the completion -/

/-- **M7 (zero arity, completion)**: for `b = 0` the completed space (a single point,
`baryComplete_zero_arity_eq`) is locally compact at its point: the whole space is an open
neighbourhood, and one member of any open cover covers it. -/
theorem completion_zero_arity_locallyCompact (x : BaryComplete TreeN.zero) :
    (completionTopology TreeN.zero).LocallyCompactAt x :=
  ⟨fun _ => True, ⟨fun _ => True, (completionTopology TreeN.zero).isOpen_univ, True.intro,
      fun _ _ => True.intro⟩,
    fun _ _ _ hcov => by
      obtain ⟨i, hi⟩ := hcov x True.intro
      exact ⟨[i], fun y _ => ⟨i, Or.inl rfl, by rw [baryComplete_zero_arity_eq y x]; exact hi⟩⟩⟩

/-- **M7 (necessity of the child witness)**: the global negative statement fails at arity zero,
so it cannot hold without a child direction; and indeed `Child 0` is empty. -/
theorem completion_zero_arity_not_nowhere :
    ¬ (∀ x : BaryComplete TreeN.zero, ¬ (completionTopology TreeN.zero).LocallyCompactAt x) ∧
      (Child TreeN.zero → False) :=
  ⟨fun h => h (embedBary (BaryPtE.mk (vertexPt [])))
      (completion_zero_arity_locallyCompact _), Child.zero_empty⟩

/-! ## Task 33 §T. The tracked-flow pseudometric and its extensional quotient (S3) -/

/-- **`trackedFlowDist` is a pseudometric on the raw tracked carrier**: nonnegative, symmetric,
zero on the diagonal, triangle inequality; its zero set is exactly flow equality
(`trackedFlowDist_eq_zero_iff`), not equality of the tracked data. -/
theorem trackedFlowDist_pseudometric :
    (∀ T U : TrackedSummableFlow b, 𝟘 ≤ trackedFlowDist T U) ∧
      (∀ T U : TrackedSummableFlow b, trackedFlowDist T U = trackedFlowDist U T) ∧
      (∀ T : TrackedSummableFlow b, trackedFlowDist T T = 𝟘) ∧
      (∀ T U V : TrackedSummableFlow b,
        trackedFlowDist T V ≤ trackedFlowDist T U + trackedFlowDist U V) :=
  ⟨trackedFlowDist_nonneg, trackedFlowDist_symm, trackedFlowDist_self, trackedFlowDist_triangle⟩

/-- Extensional equivalence of tracked flows: equal underlying edge flows. -/
def TrackedFlowEqv (T U : TrackedSummableFlow b) : Prop := T.flow.fn = U.flow.fn

/-- **The extensional quotient** of the tracked carrier. -/
def TrackedFlowQ (b : TreeN) : Type := Quot (@TrackedFlowEqv b)

def TrackedFlowQ.mk (T : TrackedSummableFlow b) : TrackedFlowQ b := Quot.mk _ T

/-- The induced distance on the extensional quotient (a double `Quot.lift`). -/
def trackedFlowQDist : TrackedFlowQ b → TrackedFlowQ b → TreeR QStar :=
  Quot.lift (fun T => Quot.lift (fun U => trackedFlowDist T U)
      (fun _ _ h => trackedFlowDist_indep rfl h))
    (fun _ _ h => funext (Quot.ind fun _ => trackedFlowDist_indep h rfl))

theorem trackedFlowQDist_mk (T U : TrackedSummableFlow b) :
    trackedFlowQDist (TrackedFlowQ.mk T) (TrackedFlowQ.mk U) = trackedFlowDist T U := rfl

theorem trackedFlowQDist_nonneg (x y : TrackedFlowQ b) : 𝟘 ≤ trackedFlowQDist x y := by
  induction x using Quot.ind with | mk T => ?_
  induction y using Quot.ind with | mk U => ?_
  exact trackedFlowDist_nonneg T U

theorem trackedFlowQDist_symm (x y : TrackedFlowQ b) : trackedFlowQDist x y = trackedFlowQDist y x := by
  induction x using Quot.ind with | mk T => ?_
  induction y using Quot.ind with | mk U => ?_
  exact trackedFlowDist_symm T U

theorem trackedFlowQDist_self (x : TrackedFlowQ b) : trackedFlowQDist x x = 𝟘 := by
  induction x using Quot.ind with | mk T => ?_
  exact trackedFlowDist_self T

theorem trackedFlowQDist_triangle (x y z : TrackedFlowQ b) :
    trackedFlowQDist x z ≤ trackedFlowQDist x y + trackedFlowQDist y z := by
  induction x using Quot.ind with | mk T => ?_
  induction y using Quot.ind with | mk U => ?_
  induction z using Quot.ind with | mk V => ?_
  exact trackedFlowDist_triangle T U V

/-- **Separation law on the quotient**: zero distance is equality of extensional classes. -/
theorem trackedFlowQDist_eq_zero_iff (x y : TrackedFlowQ b) : trackedFlowQDist x y = 𝟘 ↔ x = y := by
  induction x using Quot.ind with | mk T => ?_
  induction y using Quot.ind with | mk U => ?_
  constructor
  · intro h
    exact Quot.sound ((trackedFlowDist_eq_zero_iff T U).mp h)
  · intro h
    rw [h]
    exact trackedFlowQDist_self _

/-- **S3. A genuine metric on the extensional quotient of the tracked carrier**. -/
theorem trackedFlowQDist_metric :
    (∀ x y : TrackedFlowQ b, 𝟘 ≤ trackedFlowQDist x y) ∧
      (∀ x y : TrackedFlowQ b, trackedFlowQDist x y = trackedFlowQDist y x) ∧
      (∀ x y z : TrackedFlowQ b, trackedFlowQDist x z ≤ trackedFlowQDist x y + trackedFlowQDist y z) ∧
      (∀ x y : TrackedFlowQ b, trackedFlowQDist x y = 𝟘 ↔ x = y) :=
  ⟨trackedFlowQDist_nonneg, trackedFlowQDist_symm, trackedFlowQDist_triangle,
    trackedFlowQDist_eq_zero_iff⟩

namespace Task33ZeroArityTests

/-- `b = 0`: the completed space is a single point. -/
theorem test_b0_singleton (x y : BaryComplete TreeN.zero) : x = y := baryComplete_zero_arity_eq x y

/-- `b = 0`: the embedded root vertex is a point at which the completion is locally compact. -/
theorem test_b0_locallyCompact_root :
    (completionTopology TreeN.zero).LocallyCompactAt (embedBary (BaryPtE.mk (vertexPt []))) :=
  completion_zero_arity_locallyCompact _

/-- `b = 0`: there is no child direction to feed the positive-arity theorem. -/
theorem test_b0_no_child : Child TreeN.zero → False := completion_zero_arity_not_nowhere.2

end Task33ZeroArityTests

/-! ## Task 34 §A. The choice-free tracked-approximation quotient -/

/-- **A1. Tracked-approximation data**: a real coordinate family `coords`, an explicitly supplied
sequence `approx` of rational barycentric points, and a proof of `TrackedRealApprox coords approx`.
(No `RealFlowRep`, no tail modulus: this carrier is distinct from `TrackedSummableFlow`.) -/
structure TrackedApproxData (b : TreeN) where
  coords : Word (Child b) → TreeR QStar
  approx : TreeN → BaryPtE b
  isTracked : TrackedRealApprox coords approx

/-- The reconstructed completion point of tracked-approximation data. -/
def TrackedApproxData.point (T : TrackedApproxData b) : BaryComplete b :=
  reconstructTracked T.coords T.approx T.isTracked

theorem TrackedApproxData.coordC_point (T : TrackedApproxData b) (e : Word (Child b)) :
    coordC T.point e = T.coords e :=
  coordC_reconstructTracked T.coords T.approx T.isTracked e

/-- **A2. Extensional equivalence**: equality of the coordinate functions. -/
def TrackedApproxEqv (T U : TrackedApproxData b) : Prop := T.coords = U.coords

/-- **A2. The extensional quotient of tracked-approximation data.** -/
def TrackedApproxQ (b : TreeN) : Type := Quot (@TrackedApproxEqv b)

def TrackedApproxQ.mk (T : TrackedApproxData b) : TrackedApproxQ b := Quot.mk _ T

/-- Reconstruction respects the extensional equivalence. -/
theorem TrackedApproxData.point_congr {T U : TrackedApproxData b} (h : TrackedApproxEqv T U) :
    T.point = U.point :=
  coordC_injective fun e => by rw [T.coordC_point, U.coordC_point, h]

/-- **A2. The reconstruction map** from the quotient to the completion (a `Type`-level function,
defined by `Quot.lift` of `reconstructTracked`). -/
def TrackedApproxQ.toPoint : TrackedApproxQ b → BaryComplete b :=
  Quot.lift TrackedApproxData.point fun _ _ h => TrackedApproxData.point_congr h

theorem TrackedApproxQ.toPoint_mk (T : TrackedApproxData b) :
    (TrackedApproxQ.mk T).toPoint = reconstructTracked T.coords T.approx T.isTracked := rfl

/-- The completed coordinates of the image of a class are its coordinate function. -/
theorem TrackedApproxQ.coordC_toPoint_mk (T : TrackedApproxData b) (e : Word (Child b)) :
    coordC (TrackedApproxQ.mk T).toPoint e = T.coords e :=
  T.coordC_point e

/-- **A2. Injectivity** of the reconstruction map. -/
theorem TrackedApproxQ.toPoint_injective : Function.Injective (TrackedApproxQ.toPoint (b := b)) := by
  intro x y h
  induction x using Quot.ind with | mk T => ?_
  induction y using Quot.ind with | mk U => ?_
  apply Quot.sound
  funext e
  rw [← T.coordC_point e, ← U.coordC_point e]
  exact congrArg (fun z => coordC z e) h

/-- **A2. Propositional surjectivity, without `ChoiceNN`**: every completion point is the
reconstruction of some tracked-approximation class (existence of an approximation sequence is
the Prop-level statement `tracked_exists_of_point`; no witness is extracted into `Type`). -/
theorem TrackedApproxQ.toPoint_surjective : Function.Surjective (TrackedApproxQ.toPoint (b := b)) := by
  intro x
  obtain ⟨a, ha⟩ := tracked_exists_of_point x
  exact ⟨TrackedApproxQ.mk ⟨coordC x, a, ha⟩,
    coordC_injective fun e => coordC_reconstructTracked (coordC x) a ha e⟩

/-- **A2. Choice-free propositional bijectivity** of the reconstruction map. -/
theorem TrackedApproxQ.toPoint_bijective : BijectiveMap (TrackedApproxQ.toPoint (b := b)) :=
  ⟨TrackedApproxQ.toPoint_injective, TrackedApproxQ.toPoint_surjective⟩

/-- Canonical tracked data of a Cauchy representative (its modulated terms). -/
def TrackedApproxData.ofRep (p : BaryCSeq b) : TrackedApproxData b :=
  ⟨coordC (BaryComplete.mk p), fun k => p.seq (p.mod k), tracked_of_rep p⟩

/-- **A2 (supplement). An explicit inverse by descent.** The canonical tracked data of a Cauchy
representative has a class depending only on the completion point (its coordinate function is
`coordC` of the point); hence `Quot.lift` on `BaryComplete b` defines a `Type`-level inverse.  No
witness is extracted from a quotient class: the map is the descent of a function on representatives. -/
def TrackedApproxQ.ofPoint : BaryComplete b → TrackedApproxQ b :=
  Quot.lift (fun p => TrackedApproxQ.mk (TrackedApproxData.ofRep p)) fun p q h =>
    Quot.sound (show coordC (BaryComplete.mk p) = coordC (BaryComplete.mk q) by
      rw [show BaryComplete.mk p = BaryComplete.mk q from Quot.sound h])

theorem TrackedApproxQ.toPoint_ofPoint (x : BaryComplete b) : (TrackedApproxQ.ofPoint x).toPoint = x := by
  induction x using Quot.ind with | mk p => ?_
  exact reconstructTracked_of_rep p

theorem TrackedApproxQ.ofPoint_toPoint (x : TrackedApproxQ b) : TrackedApproxQ.ofPoint x.toPoint = x :=
  TrackedApproxQ.toPoint_injective (TrackedApproxQ.toPoint_ofPoint _)

/-- **A3. The transported distance** on the tracked-approximation quotient. -/
def trackedApproxQDist (x y : TrackedApproxQ b) : TreeR QStar := completedDist x.toPoint y.toPoint

/-- **A3. Exact distance preservation** (by construction). -/
theorem trackedApproxQDist_toPoint (x y : TrackedApproxQ b) :
    completedDist x.toPoint y.toPoint = trackedApproxQDist x y := rfl

/-- **A3. Genuine metric** on the tracked-approximation quotient (separation uses injectivity). -/
theorem trackedApproxQDist_metric :
    (∀ x y : TrackedApproxQ b, 𝟘 ≤ trackedApproxQDist x y) ∧
      (∀ x y : TrackedApproxQ b, trackedApproxQDist x y = trackedApproxQDist y x) ∧
      (∀ x y z : TrackedApproxQ b, trackedApproxQDist x z ≤ trackedApproxQDist x y + trackedApproxQDist y z) ∧
      (∀ x y : TrackedApproxQ b, trackedApproxQDist x y = 𝟘 ↔ x = y) :=
  ⟨fun _ _ => completedDist_nonneg _ _, fun _ _ => completedDist_symm _ _,
    fun _ _ _ => completedDist_triangle _ _ _,
    fun x y => ⟨fun h => TrackedApproxQ.toPoint_injective ((completedDist_eq_zero_iff _ _).mp h),
      fun h => by rw [h]; exact completedDist_self _⟩⟩

/-- **A3. Intrinsic `L¹` characterisation**: on representatives, the transported distance is the
unique `FlowL1Distance` of the two coordinate functions. -/
theorem trackedApproxQDist_flowL1_iff (T U : TrackedApproxData b) (r : TreeR QStar) :
    FlowL1Distance T.coords U.coords r ↔ r = trackedApproxQDist (TrackedApproxQ.mk T) (TrackedApproxQ.mk U) := by
  have h := flowL1Distance_coordC_iff T.point U.point r
  rw [funext T.coordC_point, funext U.coordC_point] at h
  exact h

theorem trackedApproxQDist_flowL1 (T U : TrackedApproxData b) :
    FlowL1Distance T.coords U.coords (trackedApproxQDist (TrackedApproxQ.mk T) (TrackedApproxQ.mk U)) :=
  (trackedApproxQDist_flowL1_iff T U _).mpr rfl

/-- **A3. Isometric bijection, packaged** (Prop-level). -/
theorem trackedApproxQ_isometric_bijection :
    BijectiveMap (TrackedApproxQ.toPoint (b := b)) ∧
      ∀ x y : TrackedApproxQ b, completedDist x.toPoint y.toPoint = trackedApproxQDist x y :=
  ⟨TrackedApproxQ.toPoint_bijective, trackedApproxQDist_toPoint⟩

/-! ## Task 34 §A4. Comparison with the tracked-flow quotient `TrackedFlowQ` -/

/-- **A4. The canonical map** `TrackedFlowQ b → BaryComplete b` (descent of
`TrackedSummableFlow.point`). -/
def TrackedFlowQ.toPoint : TrackedFlowQ b → BaryComplete b :=
  Quot.lift TrackedSummableFlow.point fun T U h => coordC_injective fun e => by
    unfold TrackedSummableFlow.point
    rw [coordC_reconstructRep, coordC_reconstructRep]
    exact congrFun h e

theorem TrackedFlowQ.coordC_toPoint (T : TrackedSummableFlow b) (e : Word (Child b)) :
    coordC (TrackedFlowQ.mk T).toPoint e = T.flow.fn e :=
  coordC_reconstructRep T.rep T.isTailMod e

/-- **A4. Exact isometry**: the tracked-flow quotient distance is the completed distance of the
images. -/
theorem TrackedFlowQ.toPoint_isometry (x y : TrackedFlowQ b) :
    completedDist x.toPoint y.toPoint = trackedFlowQDist x y := by
  induction x using Quot.ind with | mk T => ?_
  induction y using Quot.ind with | mk U => ?_
  rfl

/-- **A4. Injectivity** (from the isometry and the separation law). -/
theorem TrackedFlowQ.toPoint_injective : Function.Injective (TrackedFlowQ.toPoint (b := b)) :=
  fun x y h => (trackedFlowQDist_eq_zero_iff x y).mp (by
    rw [← TrackedFlowQ.toPoint_isometry, h, completedDist_self])

/-- **A4. The choice-free map** `TrackedFlowQ b → TrackedApproxQ b` (explicit tracked approximation
`repTracked` from the supplied representatives and tail modulus). -/
def TrackedSummableFlow.toApproxData (T : TrackedSummableFlow b) : TrackedApproxData b :=
  ⟨T.flow.fn, repTracked T.rep T.tailMod, trackedRealApprox_rep T.rep T.isTailMod⟩

def TrackedFlowQ.toApproxQ : TrackedFlowQ b → TrackedApproxQ b :=
  Quot.lift (fun T => TrackedApproxQ.mk T.toApproxData) fun _ _ h => Quot.sound h

/-- The two routes to the completion commute. -/
theorem TrackedFlowQ.toApproxQ_toPoint (x : TrackedFlowQ b) : x.toApproxQ.toPoint = x.toPoint := by
  induction x using Quot.ind with | mk T => ?_
  exact coordC_injective fun e =>
    (TrackedApproxQ.coordC_toPoint_mk T.toApproxData e).trans (TrackedFlowQ.coordC_toPoint T e).symm

theorem TrackedFlowQ.toApproxQ_injective : Function.Injective (TrackedFlowQ.toApproxQ (b := b)) :=
  fun x y h => TrackedFlowQ.toPoint_injective (by
    rw [← TrackedFlowQ.toApproxQ_toPoint, ← TrackedFlowQ.toApproxQ_toPoint, h])

/-- `toApproxQ` is an isometry for the two quotient distances. -/
theorem TrackedFlowQ.toApproxQ_isometry (x y : TrackedFlowQ b) :
    trackedApproxQDist x.toApproxQ y.toApproxQ = trackedFlowQDist x y := by
  unfold trackedApproxQDist
  rw [TrackedFlowQ.toApproxQ_toPoint, TrackedFlowQ.toApproxQ_toPoint, TrackedFlowQ.toPoint_isometry]

/-- **The exact missing data principle** for surjectivity of `TrackedFlowQ.toPoint`: every
completion point admits (propositionally) edge representatives of its coordinate flow and a tail
modulus. -/
def TrackedFlowData (b : TreeN) : Prop :=
  ∀ x : BaryComplete b, Nonempty (RealFlowRep (flowOfC x)) ∧ ∃ μ, RealTailMod (coordC x) μ

/-- **A4. Pointwise range criterion**: a completion point lies in the image of
`TrackedFlowQ.toPoint` **iff** its coordinate flow admits edge representatives and a tail modulus. -/
theorem TrackedFlowQ.mem_range_iff (x : BaryComplete b) :
    (∃ q : TrackedFlowQ b, q.toPoint = x) ↔
      Nonempty (RealFlowRep (flowOfC x)) ∧ ∃ μ, RealTailMod (coordC x) μ := by
  constructor
  · intro ⟨q, hq⟩
    induction q using Quot.ind with | mk T => ?_
    have hc : T.flow.fn = coordC x := funext fun e => by
      rw [← TrackedFlowQ.coordC_toPoint T e]
      exact congrArg (fun z => coordC z e) hq
    have hflow : T.flow = flowOfC x := realFlow_ext hc
    refine ⟨⟨hflow ▸ T.rep⟩, T.tailMod, ?_⟩
    rw [← hc]
    exact T.isTailMod
  · intro ⟨⟨R⟩, μ, hμ⟩
    exact ⟨TrackedFlowQ.mk ⟨flowOfC x, R, μ, hμ⟩,
      coordC_injective fun e => coordC_reconstructRep R hμ e⟩

/-- **A4. Exact surjectivity criterion**: `TrackedFlowQ.toPoint` is surjective **iff** the data
principle `TrackedFlowData b` holds.  (Surjectivity is not asserted unconditionally.) -/
theorem TrackedFlowQ.toPoint_surjective_iff :
    Function.Surjective (TrackedFlowQ.toPoint (b := b)) ↔ TrackedFlowData b :=
  ⟨fun hs x => (TrackedFlowQ.mem_range_iff x).mp (hs x),
    fun hD x => (TrackedFlowQ.mem_range_iff x).mpr (hD x)⟩

/-- The same criterion for the comparison map into the tracked-approximation quotient. -/
theorem TrackedFlowQ.toApproxQ_surjective_iff :
    Function.Surjective (TrackedFlowQ.toApproxQ (b := b)) ↔ TrackedFlowData b := by
  rw [← TrackedFlowQ.toPoint_surjective_iff]
  constructor
  · intro hs x
    obtain ⟨q, hq⟩ := hs (TrackedApproxQ.ofPoint x)
    exact ⟨q, by rw [← TrackedFlowQ.toApproxQ_toPoint, hq, TrackedApproxQ.toPoint_ofPoint]⟩
  · intro hs y
    obtain ⟨q, hq⟩ := hs y.toPoint
    exact ⟨q, TrackedApproxQ.toPoint_injective (by rw [TrackedFlowQ.toApproxQ_toPoint, hq])⟩

/-- **A4 / H. Sufficient Foundation principles**: `SequenceLifting QStar` and `ChoiceNN` together
imply the data principle, hence surjectivity of `TrackedFlowQ.toPoint`. -/
theorem trackedFlowData_of_lifting_choiceNN (hl : TreeR.SequenceLifting QStar) (hN : TreeR.ChoiceNN) :
    TrackedFlowData b := fun x =>
  ⟨realFlowRep_of_lifting hl (flowOfC x), tailMod_of_choiceNN hN (flowOfC x) (realTailCond_coordC x)⟩

/-! ## Task 34 §H. Scope of the tracked-flow data principle (proved implications only) -/

/-- **H1.** The canonical tracked summable flow of a rational barycentric point: its rational flow,
the constant-sequence edge representatives `ratFlowRep`, and the constant tail modulus given by the
maximal support depth (all explicit data; no choice). -/
def TrackedSummableFlow.ofRat (p : BaryPt b) : TrackedSummableFlow b :=
  ⟨(flowOfPt p).toRealFlow, ratFlowRep (flowOfPt p), fun _ => maxDepth p.coef.supp,
    realTailMod_of_ratTailMod (flowOfPt p) (ratTailMod_of_finite (flowOfPt p)
      (fun _ he => realize_deep_of_supp p (supp_depth_bound p) he))⟩

theorem TrackedSummableFlow.ofRat_point (p : BaryPt b) :
    (TrackedSummableFlow.ofRat p).point = embedBary (BaryPtE.mk p) := by
  unfold TrackedSummableFlow.point TrackedSummableFlow.ofRat
  rw [reconstructRep_ratFlow]
  exact ratFlowPoint_flowOfPt p (supp_depth_bound p)

/-- **H1. The data principle holds on every embedded rational point**, without any choice
principle: each `embedBary p` lies in the range of `TrackedFlowQ.toPoint`. -/
theorem trackedFlowQ_range_embedded (p : BaryPtE b) : ∃ q : TrackedFlowQ b, q.toPoint = embedBary p := by
  induction p using Quot.ind with | mk p => ?_
  exact ⟨TrackedFlowQ.mk (TrackedSummableFlow.ofRat p), TrackedSummableFlow.ofRat_point p⟩

/-- **H1 (pointwise data).** For embedded rational points the two data requirements of
`TrackedFlowData` are met. -/
theorem trackedFlowData_at_embedded (p : BaryPtE b) :
    Nonempty (RealFlowRep (flowOfC (embedBary p))) ∧ ∃ μ, RealTailMod (coordC (embedBary p)) μ :=
  (TrackedFlowQ.mem_range_iff _).mp (trackedFlowQ_range_embedded p)

/-- **H2. Arity zero**: the data principle holds unconditionally (the completion is a single point). -/
theorem trackedFlowData_zero : TrackedFlowData TreeN.zero := fun x =>
  (TrackedFlowQ.mem_range_iff x).mp (by
    obtain ⟨q, hq⟩ := trackedFlowQ_range_embedded (BaryPtE.mk (vertexPt (b := TreeN.zero) []))
    exact ⟨q, baryComplete_zero_arity_eq _ _⟩)

/-- **H2.** Hence `TrackedFlowQ.toPoint` is a bijection at arity zero, with no extra principle. -/
theorem trackedFlowQ_toPoint_surjective_zero : Function.Surjective (TrackedFlowQ.toPoint (b := TreeN.zero)) :=
  TrackedFlowQ.toPoint_surjective_iff.mpr trackedFlowData_zero

/-- **H3. Density of the tracked-flow range**: every nonempty open set of the completion meets the
range of `TrackedFlowQ.toPoint` (choice-free; from `embed_dense_open` and H1). -/
theorem trackedFlowQ_range_dense {U : BaryComplete b → Prop} (hU : (completionTopology b).IsOpen U)
    {x : BaryComplete b} (hx : U x) : ∃ q : TrackedFlowQ b, U q.toPoint := by
  obtain ⟨p, hp⟩ := embed_dense_open hU hx
  obtain ⟨q, hq⟩ := trackedFlowQ_range_embedded p
  exact ⟨q, hq ▸ hp⟩

namespace Task34ATests

open BaryMetricExamples Task32BTests Task32DTests

/-- Tracked data of a rational point (constant approximation). -/
def constData (q : BaryPtE b) : TrackedApproxData b :=
  ⟨fun e => TreeR.ofQ (realizeE q e), fun _ => q, tracked_const q⟩

theorem constData_point (q : BaryPtE b) : (TrackedApproxQ.mk (constData q)).toPoint = embedBary q :=
  reconstructTracked_const q

theorem constData_dist (p q : BaryPtE b) :
    trackedApproxQDist (TrackedApproxQ.mk (constData p)) (TrackedApproxQ.mk (constData q)) =
      TreeR.ofQ (bdistE p q) := by
  unfold trackedApproxQDist
  rw [constData_point, constData_point, completedDist_embed]

/-- `b = 0`: the tracked-approximation quotient is a single point. -/
theorem test_b0_subsingleton (x y : TrackedApproxQ TreeN.zero) : x = y :=
  TrackedApproxQ.toPoint_injective (baryComplete_zero_arity_eq _ _)

/-- `b = 1`: root and child at transported distance `1`. -/
theorem test_b1_dist :
    trackedApproxQDist (TrackedApproxQ.mk (constData (BaryPtE.mk (vertexPt ([] : Word (Child TreeN.one))))))
      (TrackedApproxQ.mk (constData (BaryPtE.mk (vertexPt [u1])))) = 𝟙 := by
  rw [constData_dist, bdistE_mk, test_b1_root_child]
  rfl

/-- `b = 2`: siblings at transported distance `2`. -/
theorem test_b2_dist :
    trackedApproxQDist (TrackedApproxQ.mk (constData (BaryPtE.mk (vertexPt [d0]))))
      (TrackedApproxQ.mk (constData (BaryPtE.mk (vertexPt [d1])))) = 𝟙 + 𝟙 := by
  rw [constData_dist, bdistE_mk, test_b2_siblings, TreeR.ofQ_add]
  rfl

/-- `b = 4`: siblings at transported distance `2`. -/
theorem test_b4_dist :
    trackedApproxQDist (TrackedApproxQ.mk (constData (BaryPtE.mk (vertexPt [h0]))))
      (TrackedApproxQ.mk (constData (BaryPtE.mk (vertexPt [h1])))) = 𝟙 + 𝟙 := by
  rw [constData_dist, bdistE_mk, test_b4_siblings, TreeR.ofQ_add]
  rfl

/-- Infinite-support point: `geoPoint h0` is reached by the tracked-approximation quotient
(propositional surjectivity) and by the explicit descended inverse. -/
theorem test_geo_surj : ∃ q : TrackedApproxQ four, q.toPoint = geoPoint h0 :=
  TrackedApproxQ.toPoint_surjective _

theorem test_geo_ofPoint : (TrackedApproxQ.ofPoint (geoPoint h0)).toPoint = geoPoint h0 :=
  TrackedApproxQ.toPoint_ofPoint _

/-- The tracked flow of the geometric point (supplied representatives and tail modulus). -/
def geoTracked : TrackedSummableFlow four := ⟨geoR, ratFlowRep (geoFlow h0), fun k => k, geoR_tail⟩

/-- `geoPoint h0` lies in the image of `TrackedFlowQ.toPoint` (explicit data). -/
theorem test_geo_trackedFlow : (TrackedFlowQ.mk geoTracked).toPoint = geoPoint h0 :=
  coordC_injective fun e => by
    rw [TrackedFlowQ.coordC_toPoint, coordC_geoPoint]
    rfl

/-- The two quotient routes agree on the geometric point. -/
theorem test_geo_routes : (TrackedFlowQ.mk geoTracked).toApproxQ = TrackedApproxQ.ofPoint (geoPoint h0) :=
  TrackedApproxQ.toPoint_injective (by
    rw [TrackedFlowQ.toApproxQ_toPoint, test_geo_trackedFlow, TrackedApproxQ.toPoint_ofPoint])

/-- The geometric point is not an embedded rational vertex: its distance from the root vertex is
at least `1/2` in the transported metric. -/
theorem test_geo_root_dist :
    TreeR.ofQ (eps TreeN.one) ≤ trackedApproxQDist (TrackedApproxQ.ofPoint (geoPoint h0))
      (TrackedApproxQ.mk (constData (BaryPtE.mk (vertexPt [])))) := by
  unfold trackedApproxQDist
  rw [TrackedApproxQ.toPoint_ofPoint, constData_point]
  exact Task32ETests.test_geo_root_dist.2

/-- The data principle at arities `1, 2, 4` under `SequenceLifting QStar` and `ChoiceNN`. -/
theorem test_trackedFlowData_arities (hl : TreeR.SequenceLifting QStar) (hN : TreeR.ChoiceNN) :
    TrackedFlowData TreeN.one ∧ TrackedFlowData TreeN.two ∧ TrackedFlowData four :=
  ⟨trackedFlowData_of_lifting_choiceNN hl hN, trackedFlowData_of_lifting_choiceNN hl hN,
    trackedFlowData_of_lifting_choiceNN hl hN⟩

end Task34ATests

end SComplex

end LocalStar

end
