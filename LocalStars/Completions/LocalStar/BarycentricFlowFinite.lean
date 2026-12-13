module

public import LocalStar.BarycentricMetric

@[expose] public section

/-!
# Task 32A — finite edge-flow foundations of rational barycentric points

Scalars: `QStar`; points: the Task 22 rational barycentric points `BaryPt b`; edge coordinates: the
Task 22 realization `realize p e` (the barycentric mass of the vertices whose root path contains the
edge `e`; no second edge-coordinate representation is introduced); finite sums: `sumL` / `sumC` over
the existing enumerations `Child.enum b`, `Ground.levelL`, `Ground.ballL` and the shells `shellL`.
Orientation: the children of `v` are `c :: v`; a nonempty word names its incoming edge; the empty word
is the root.  Everything holds for an arbitrary arity `b : TreeN`, including `b = 0`.

**A. Finite conservation.**  `realize_eq_subtree_mass` (A1: an edge coordinate is the mass of the
subtree below the edge; `inSubtree_iff`); `realize_flow` (A2: for a nonempty `v`,
`realize p v = p(v) + Σ_c realize p (c :: v)` — the exact total-outflow identity); `realize_root_flow`
(A3: `1 = p(root) + Σ_c realize p [c]`); `realize_out_bounds` (A4); `realize_flow_eqv`,
`realize_root_flow_eqv`, `flowOfPt_eqv` (A5: invariance under `BaryPt.Eqv`).

**B. Finite levels.**  `levelQ F n = Σ_{depth e = n} F e`; `levelL_nodup_complete` (B1, B2),
`levelQ_enum_indep` (enumeration independence); `levelQ_succ_le` / `realize_level_bounds` (B3, B4);
`realize_level_conservation`, `realize_mass_telescope`, `realize_shell_mass` (B5);
`first_moment`, `firstMoment_eqv`, `bdist_root_eq_firstMoment` (B6: for a point supported in depth
`≤ N`, `Σ_{1 ≤ depth e ≤ N} realize p e = Σ_v depth(v) · p(v)`).

**C. Rational flows and truncations.**  `RatFlow b` (zero root coordinate, nonnegativity, root
outflow `≤ 1`, nonroot conservation inequalities), reconstructed weights `weightQ`
(`weightQ_nonneg`, `mass_identityQ`, `weightQ_flowOfPt`); `truncPt F N` with `truncPt_props`
(C1–C3), `truncPt_zero_eqv` (`N = 0`), `realize_trunc_le` / `realize_trunc` (C4),
`realize_trunc_deep` (C5), `trunc_dist` / `trunc_dist_of_le` (C6: for `N ≤ M`,
`bdist (trunc_N F) (trunc_M F) = Σ_{N < depth e ≤ M} F e`); `RatTailMod`, `trunc_cauchy` (explicit
Cauchy modulus from a supplied tail modulus); `trunc_flowOfPt` (every rational point is recovered from
its own flow).

**Example.**  `geoFlow c` — the geometric ray flow (`2^{-n}` on `c^n`), a rational flow with
infinite but summable support (`geo_level`, `geo_shell`, `geo_tailMod`, `geo_weight_chain`,
`geo_weight_root`).

Provenance: the conservation, truncation, first-moment and geometric-flow proofs were salvaged from
the unpublished working tree of the interrupted Task 32 session and re-checked here against the
unchanged Task 31 release; the shell and ray helpers were extracted from its rational part.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ)
open Word (depth)

namespace LocalStar

namespace SComplex

open FTree Ground Energy

variable {b : TreeN}

/-! ## Local order and depth facts

Small facts about the root-path coordinates.  Equivalent statements exist in the Task 31 module
`LocalStar.BarycentricInfiniteSupport`; that module cannot be imported here within the import-depth
budget (the regression module of this file must stay at depth `≤ 22`), and relocating them would be a
refactor of accepted modules, so they are re-proved here under distinct names. -/

-- (`flow_depth_le_appL`, `flow_depth_le_of_mem_sufs`, `flow_ecoord_zero_of_depth_lt`,
-- `flow_ecoord_nonneg` relocated unchanged to `LocalStar.BarycentricMetric`, Task 32C.)

/-- The root vertex has the zero edge flow. -/
theorem flow_realize_root (e : Word (Child b)) : realize (vertexPt ([] : Word (Child b))) e = 𝟘 := by
  rw [realize_vertex, xcoord_fn]
  exact ecoord_not_mem fun h => h

/-- Every edge coordinate of a barycentric point is nonnegative. -/
theorem flow_realize_nonneg (p : BaryPt b) (e : Word (Child b)) : 𝟘 ≤ realize p e :=
  sumL_nonneg fun v _ => mul_nonneg (p.nonneg v) (flow_ecoord_nonneg v e)

theorem flow_sub_eps_le (m n : TreeN) : eps (K := QStar) m + -eps n ≤ eps m := by
  have h := add_le_add_left (eps (K := QStar) m) (neg_le_neg (eps_nonneg n))
  rw [neg_zero, add_zero] at h
  exact h

-- (`nonempty_of_level` relocated unchanged to `LocalStar.BarycentricMetric`, Task 32C.)


/-! ## The ray through a child -/

/-- Membership of a word in the infinite ray `[], [c], [c,c], …`. -/
def onRay (c : Child b) : Word (Child b) → Bool
  | [] => true
  | d :: v => decide (d = c) && onRay c v

theorem bool_and_right {a c : Bool} (h : (a && c) = true) : c = true := by
  cases a
  · exact nomatch h
  · exact h

theorem bool_and_left {a c : Bool} (h : (a && c) = true) : a = true := by
  cases a
  · exact nomatch h
  · rfl

theorem bool_and_false (a : Bool) : (a && false) = false := by
  cases a <;> rfl

/-- A word on the ray is the chain word of its depth. -/
theorem eq_chainW_of_onRay (c : Child b) : (x : Word (Child b)) → onRay c x = true →
    x = chainW c (depth x)
  | [], _ => rfl
  | d :: x, h => by
    have hd : d = c := of_decide_eq_true (bool_and_left h)
    rw [hd, eq_chainW_of_onRay c x (bool_and_right h)]
    show c :: chainW c (depth x) = c :: chainW c (depth (chainW c (depth x)))
    rw [depth_chainW]

/-- Suffixes of ray words are ray words. -/
theorem onRay_of_appL (c : Child b) : (k e : Word (Child b)) → onRay c (appL k e) = true →
    onRay c e = true
  | [], _, h => h
  | _ :: k, e, h => onRay_of_appL c k e (bool_and_right h)

/-- A word off the ray has all its children off the ray. -/
theorem onRay_cons_of_false (c d : Child b) {v : Word (Child b)} (h : onRay c v = false) :
    onRay c (d :: v) = false := by
  show (decide (d = c) && onRay c v) = false
  rw [h]
  exact bool_and_false _

/-- The only word of depth `n` on the ray is `c^n`. -/
theorem onRay_false_of_level (c : Child b) {n : TreeN} {x : Word (Child b)} (hx : depth x = n)
    (hne : x ≠ chainW c n) : onRay c x = false := by
  cases h : onRay c x with
  | false => rfl
  | true =>
    have e := eq_chainW_of_onRay c x h
    rw [hx] at e
    exact absurd e hne

/-- **The ray flow**: value `1` on every nonempty edge of the ray through `c`, `0` elsewhere. -/
theorem onRay_chainW (c : Child b) : (n : TreeN) → onRay c (chainW c n) = true
  | [] => rfl
  | _ :: n => by
    show (decide (c = c) && onRay c (chainW c n)) = true
    rw [onRay_chainW c n, decide_eq_true rfl]
    rfl


/-! ## One-vertex conservation of the edge coordinates -/

-- (`ecoord_cons_split`, `sumC_pt_cons`, `ecoord_flow`, `ecoord_root_flow` relocated unchanged to
-- `LocalStar.BarycentricMetric`, Task 32C.)

/-! ## A2, A3. The finite edge-flow identities -/

theorem coef_ind_dedup (p : BaryPt b) (v : Word (Child b)) :
    ind (memB v (dedupL p.coef.supp)) * p.coef.fn v = p.coef.fn v := by
  cases h : memB v (dedupL p.coef.supp) with
  | true => exact one_mul _
  | false =>
    rw [ind_false, zero_mul, p.coef.vanish v (fun hm => (memB_false_iff _ _).mp h
      ((mem_dedupL _ v).mpr hm))]

/-- **A2. Finite conservation with defect**: for a nonempty edge `v`,
`realize p v = p(v) + Σ_c realize p (c :: v)`. -/
theorem realize_flow (p : BaryPt b) {v : Word (Child b)} (hv : v ≠ []) :
    realize p v = p.coef.fn v + sumC b (fun c => realize p (c :: v)) := by
  unfold realize wsum
  rw [sumL_congr (g := fun u => pt v u * p.coef.fn u +
      sumC b (fun c => p.coef.fn u * ecoord u (c :: v))) (fun u _ => by
        rw [ecoord_flow hv u, left_distrib, ← sumC_mul_left, mul_comm (p.coef.fn u) (pt v u)]),
    sumL_add, sumL_pt (nodup_dedupL _), coef_ind_dedup, sumL_sumC_swap]

/-- **A3. Root mass normalization**: `1 = p(root) + Σ_c realize p [c]`. -/
theorem realize_root_flow (p : BaryPt b) :
    (𝟙 : QStar) = p.coef.fn [] + sumC b (fun c => realize p [c]) := by
  have ht : total p.coef = 𝟙 := p.total_one
  unfold total wsum at ht
  rw [← ht]
  unfold realize wsum
  rw [sumL_congr (g := fun u => pt [] u * p.coef.fn u +
      sumC b (fun c => p.coef.fn u * ecoord u [c])) (fun u _ => by
        show p.coef.fn u = pt [] u * p.coef.fn u + sumC b (fun c => p.coef.fn u * ecoord u [c])
        rw [sumC_mul_left, mul_comm (pt [] u), ← left_distrib, ← ecoord_root_flow u, mul_one]),
    sumL_add, sumL_pt (nodup_dedupL _), coef_ind_dedup, sumL_sumC_swap]

-- (`realize_root_zero` relocated unchanged to `LocalStar.BarycentricMetric`, Task 32C.)

/-- The outgoing flow of every vertex is bounded by its incoming flow (nonroot) and by `1` (root). -/
theorem realize_child_sum_le (p : BaryPt b) {v : Word (Child b)} (hv : v ≠ []) :
    sumC b (fun c => realize p (c :: v)) ≤ realize p v := by
  rw [realize_flow p hv, add_comm]
  exact le_add_of_nonneg_right (p.nonneg v)

theorem realize_root_sum_le (p : BaryPt b) : sumC b (fun c => realize p [c]) ≤ 𝟙 := by
  rw [realize_root_flow p, add_comm]
  exact le_add_of_nonneg_right (p.nonneg [])

/-! ## Rational edge flows and their reconstructed weights -/

/-- The total outgoing rational flow of a vertex. -/
def childQ (F : Word (Child b) → QStar) (v : Word (Child b)) : QStar := sumC b (fun c => F (c :: v))

/-- **Rational locally consistent edge flows** (stated independently of any barycentric point). -/
structure RatFlow (b : TreeN) where
  fn : Word (Child b) → QStar
  root_zero : fn [] = 𝟘
  nonneg : ∀ e, 𝟘 ≤ fn e
  root_out : childQ fn [] ≤ 𝟙
  flow_le : ∀ (c : Child b) (v : Word (Child b)), childQ fn (c :: v) ≤ fn (c :: v)

/-- Reconstructed rational vertex weights. -/
def weightQ (F : Word (Child b) → QStar) : Word (Child b) → QStar
  | [] => 𝟙 + -childQ F []
  | c :: v => F (c :: v) + -childQ F (c :: v)

theorem weightQ_nonneg (F : RatFlow b) : (v : Word (Child b)) → 𝟘 ≤ weightQ F.fn v
  | [] => sub_nonneg_of_le F.root_out
  | c :: v => sub_nonneg_of_le (F.flow_le c v)

theorem weightQ_add_child (F : Word (Child b) → QStar) {v : Word (Child b)} (hv : v ≠ []) :
    weightQ F v + childQ F v = F v := by
  cases v with
  | nil => exact absurd rfl hv
  | cons c w =>
    show F (c :: w) + -childQ F (c :: w) + childQ F (c :: w) = F (c :: w)
    rw [add_assoc, neg_add_cancel, add_zero]

theorem childQ_nonneg (F : RatFlow b) (v : Word (Child b)) : 𝟘 ≤ childQ F.fn v :=
  sumC_nonneg b _ fun _ => F.nonneg _

theorem nonempty_of_levelQ {n : TreeN} {v : Word (Child b)} (h : InL v (levelL b (succ n))) :
    v ≠ [] := nonempty_of_level h

theorem sumL_levelL_succ (F : Word (Child b) → QStar) (n : TreeN) :
    sumL (levelL b (succ n)) F = sumL (levelL b n) (childQ F) := by
  show sumL (bindL kids (levelL b n)) F = _
  rw [sumL_bindL]
  exact sumL_congr fun w _ => sumL_kids w F

/-- **The rational finite-level mass identity** (for an arbitrary edge function). -/
theorem mass_identityQ (F : Word (Child b) → QStar) :
    (N : TreeN) → sumL (ballL b N) (weightQ F) + sumL (levelL b N) (childQ F) = 𝟙
  | [] => by
    show weightQ F [] + 𝟘 + (childQ F [] + 𝟘) = 𝟙
    show 𝟙 + -childQ F [] + 𝟘 + (childQ F [] + 𝟘) = 𝟙
    rw [add_zero, add_zero, add_assoc, neg_add_cancel, add_zero]
  | u :: N => by
    cases u
    show sumL (appL (ballL b N) (levelL b (succ N))) (weightQ F) + sumL (levelL b (succ N)) (childQ F) = 𝟙
    rw [sumL_appL, add_assoc, ← sumL_add,
      sumL_congr (g := F) (fun v hv => weightQ_add_child F (nonempty_of_levelQ hv)),
      sumL_levelL_succ]
    exact mass_identityQ F N

/-! ## The flow of a rational barycentric point -/

/-- **The edge flow of a rational barycentric point** (its realization). -/
def flowOfPt (p : BaryPt b) : RatFlow b where
  fn := realize p
  root_zero := realize_root_zero p
  nonneg := flow_realize_nonneg p
  root_out := realize_root_sum_le p
  flow_le := fun c v => realize_child_sum_le p (v := c :: v) (fun h => nomatch h)

/-- **The reconstructed weights of the flow of `p` are exactly the coefficients of `p`.** -/
theorem weightQ_flowOfPt (p : BaryPt b) : (v : Word (Child b)) → weightQ (realize p) v = p.coef.fn v
  | [] => by
    show 𝟙 + -sumC b (fun c => realize p [c]) = p.coef.fn []
    rw [realize_root_flow p, add_assoc, add_neg_cancel, add_zero]
  | c :: v => by
    show realize p (c :: v) + -sumC b (fun d => realize p (d :: c :: v)) = p.coef.fn (c :: v)
    rw [realize_flow p (v := c :: v) (fun h => nomatch h), add_assoc, add_neg_cancel, add_zero]

/-! ## C1–C5. The finite truncation -/

/-- Truncated coefficients: reconstructed weights at depth `≤ N`, plus the outgoing flow at depth
`N` (so a depth-`N` vertex carries its full incoming flow), zero deeper. -/
def truncCoef (F : RatFlow b) (N : TreeN) (v : Word (Child b)) : QStar :=
  ind (decide (PathLE (depth v) N)) * weightQ F.fn v + ind (decide (depth v = N)) * childQ F.fn v

theorem truncCoef_lt (F : RatFlow b) {N : TreeN} {v : Word (Child b)} (h : PathLT (depth v) N) :
    truncCoef F N v = weightQ F.fn v := by
  unfold truncCoef
  rw [decide_eq_true (TreeN.le_of_lt h), decide_eq_false (TreeN.ne_of_lt h), ind_true, ind_false,
    one_mul, zero_mul, add_zero]

theorem truncCoef_eq (F : RatFlow b) {N : TreeN} {v : Word (Child b)} (h : depth v = N) :
    truncCoef F N v = weightQ F.fn v + childQ F.fn v := by
  unfold truncCoef
  rw [decide_eq_true (h ▸ TreeN.le_refl (depth v)), decide_eq_true h, ind_true, one_mul, one_mul]

theorem truncCoef_gt (F : RatFlow b) {N : TreeN} {v : Word (Child b)} (h : PathLT N (depth v)) :
    truncCoef F N v = 𝟘 := by
  unfold truncCoef
  rw [decide_eq_false (fun h' => TreeN.not_lt_of_le h' h),
    decide_eq_false (fun e => TreeN.ne_of_lt h e.symm), ind_false, zero_mul, zero_mul, add_zero]

theorem truncCoef_nonneg (F : RatFlow b) (N : TreeN) (v : Word (Child b)) : 𝟘 ≤ truncCoef F N v :=
  add_nonneg' (mul_nonneg (ind_nonneg _) (weightQ_nonneg F v))
    (mul_nonneg (ind_nonneg _) (childQ_nonneg F v))

theorem truncCoef_vanish (F : RatFlow b) (N : TreeN) (v : Word (Child b))
    (hv : ¬ InL v (ballL b N)) : truncCoef F N v = 𝟘 := by
  cases TreeN.le_or_lt (depth v) N with
  | inl h => exact absurd ((mem_ballL N v).mpr h) hv
  | inr h => exact truncCoef_gt F h

theorem truncCoef_total (F : RatFlow b) (N : TreeN) : sumL (ballL b N) (truncCoef F N) = 𝟙 := by
  have h1 : sumL (ballL b N) (fun v => ind (decide (PathLE (depth v) N)) * weightQ F.fn v) =
      sumL (ballL b N) (weightQ F.fn) :=
    sumL_congr fun v hv => by rw [decide_eq_true ((mem_ballL N v).mp hv), ind_true, one_mul]
  have h2 : sumL (ballL b N) (fun v => ind (decide (depth v = N)) * childQ F.fn v) =
      sumL (levelL b N) (childQ F.fn) := by
    rw [← sumL_sub_carrier (f := fun v => ind (decide (depth v = N)) * childQ F.fn v)
      (nodup_levelL N) (nodup_ballL N)
      (fun v hv => (mem_ballL N v).mpr ((mem_levelL N v).mp hv ▸ TreeN.le_refl _))
      (fun v _ hv => by
        show ind (decide (depth v = N)) * childQ F.fn v = 𝟘
        rw [decide_eq_false (fun e => hv ((mem_levelL N v).mpr e)), ind_false, zero_mul])]
    exact sumL_congr fun v hv => by rw [decide_eq_true ((mem_levelL N v).mp hv), ind_true, one_mul]
  unfold truncCoef
  rw [sumL_add, h1, h2]
  exact mass_identityQ F.fn N

/-- **The finite truncation** of a rational flow at depth `N`: a rational barycentric point with the
explicit support witness `ballL b N`. -/
def truncPt (F : RatFlow b) (N : TreeN) : BaryPt b where
  coef := ⟨truncCoef F N, ballL b N, truncCoef_vanish F N⟩
  nonneg := truncCoef_nonneg F N
  total_one := by
    rw [total_witness _ (nodup_ballL N) (truncCoef_vanish F N)]
    exact truncCoef_total F N

theorem truncPt_coef (F : RatFlow b) (N : TreeN) (v : Word (Child b)) :
    (truncPt F N).coef.fn v = truncCoef F N v := rfl

/-- The truncation vanishes on every edge deeper than `N`. -/
theorem realize_trunc_deep (F : RatFlow b) {N : TreeN} {e : Word (Child b)} (h : PathLT N (depth e)) :
    realize (truncPt F N) e = 𝟘 := by
  rw [realize_witness _ (nodup_ballL N) (truncCoef_vanish F N)]
  exact sumL_eq_zero fun u hu => by
    rw [flow_ecoord_zero_of_depth_lt (TreeN.lt_of_le_of_lt ((mem_ballL N u).mp hu) h), mul_zero]

theorem depth_pos_of_ne {e : Word (Child b)} (he : e ≠ []) : PathLT TreeN.zero (depth e) := by
  cases e with
  | nil => exact absurd rfl he
  | cons c w => exact TreeN.lt_succ_of_le (TreeN.zero_le _)

theorem realize_trunc_aux (F : RatFlow b) (N : TreeN) : (j : TreeN) → (v : Word (Child b)) →
    v ≠ [] → j + depth v = N → realize (truncPt F N) v = F.fn v
  | [], v, hv, hj => by
    have hd : depth v = N := hj
    rw [realize_flow _ hv, truncPt_coef, truncCoef_eq F hd,
      sumC_eq_zero (fun c => realize_trunc_deep F (by rw [depth_cons, hd]; exact TreeN.lt_succ_self N)),
      add_zero]
    exact weightQ_add_child F.fn hv
  | u :: j, v, hv, hj => by
    cases u
    have hlt : PathLT (depth v) N := by
      rw [← hj]
      exact TreeN.lt_succ_of_le (TreeN.le_add_left _ _)
    rw [realize_flow _ hv, truncPt_coef, truncCoef_lt F hlt,
      sumC_congr (g := fun c => F.fn (c :: v)) (fun c => realize_trunc_aux F N j (c :: v)
        (fun h => nomatch h) (by rw [depth_cons, TreeN.add_succ]; exact hj))]
    exact weightQ_add_child F.fn hv

/-- **C4. The truncation realizes the flow up to depth `N`.** -/
theorem realize_trunc_le (F : RatFlow b) {N : TreeN} {e : Word (Child b)} (he : e ≠ [])
    (h : PathLE (depth e) N) : realize (truncPt F N) e = F.fn e := by
  obtain ⟨j, hj⟩ := TreeN.exists_of_le h
  exact realize_trunc_aux F N j e he (by rw [hj, TreeN.add_comm])

/-- **C4/C5 (complete form).** The realization of the truncation is `F` up to depth `N` and `0`
beyond. -/
theorem realize_trunc (F : RatFlow b) (N : TreeN) (e : Word (Child b)) :
    realize (truncPt F N) e = ind (decide (PathLE (depth e) N)) * F.fn e := by
  cases e with
  | nil => rw [realize_root_zero, F.root_zero, mul_zero]
  | cons c w =>
    cases TreeN.le_or_lt (depth (c :: w)) N with
    | inl h =>
      rw [realize_trunc_le F (e := c :: w) (fun h' => nomatch h') h, decide_eq_true h, ind_true, one_mul]
    | inr h =>
      rw [realize_trunc_deep F h, decide_eq_false (fun h' => TreeN.not_lt_of_le h' h), ind_false,
        zero_mul]

/-- A rational flow vanishing beyond depth `N` is the realization of its truncation. -/
theorem realize_trunc_of_finite (F : RatFlow b) {N : TreeN}
    (hF : ∀ e, PathLT N (depth e) → F.fn e = 𝟘) (e : Word (Child b)) :
    realize (truncPt F N) e = F.fn e := by
  cases e with
  | nil => rw [realize_root_zero, F.root_zero]
  | cons c w =>
    cases TreeN.le_or_lt (depth (c :: w)) N with
    | inl h => exact realize_trunc_le F (e := c :: w) (fun h' => nomatch h') h
    | inr h => rw [realize_trunc_deep F h, hF _ h]

/-- A rational point supported in depth `≤ N` has a flow vanishing beyond depth `N`. -/
theorem realize_deep_of_supp (p : BaryPt b) {N : TreeN}
    (hN : ∀ u, PathLT N (depth u) → p.coef.fn u = 𝟘) {e : Word (Child b)} (he : PathLT N (depth e)) :
    realize p e = 𝟘 :=
  sumL_eq_zero fun u _ => by
    cases TreeN.le_or_lt (depth u) N with
    | inl h => rw [flow_ecoord_zero_of_depth_lt (TreeN.lt_of_le_of_lt h he), mul_zero]
    | inr h => rw [hN u h, zero_mul]

/-- **Every rational point is recovered from its own flow** by a truncation at any depth bounding
its support. -/
theorem trunc_flowOfPt (p : BaryPt b) {N : TreeN} (hN : ∀ u, PathLT N (depth u) → p.coef.fn u = 𝟘) :
    BaryPt.Eqv (truncPt (flowOfPt p) N) p :=
  realize_injective fun e => realize_trunc_of_finite (flowOfPt p)
    (fun _ he => realize_deep_of_supp p hN he) e

/-! ## C6. The exact truncation distance -/

theorem sumL_ballL_add (g : Word (Child b) → QStar) (N : TreeN) : (j : TreeN) →
    sumL (ballL b (j + N)) g = sumL (ballL b N) g + sumL (shellL b N j) g
  | [] => (add_zero _).symm
  | u :: j => by
    cases u
    show sumL (appL (ballL b (j + N)) (levelL b (succ (j + N)))) g =
      sumL (ballL b N) g + sumL (appL (shellL b N j) (levelL b (succ (j + N)))) g
    rw [sumL_appL, sumL_appL, sumL_ballL_add g N j, add_assoc]

/-- **C6. The exact finite truncation distance**:
`bdist (trunc_N F) (trunc_{j+N} F) = Σ_{N < depth e ≤ j+N} F e`. -/
theorem trunc_dist (F : RatFlow b) (N j : TreeN) :
    bdist (truncPt F N) (truncPt F (j + N)) = sumL (shellL b N j) F.fn := by
  have hNJ : PathLE N (j + N) := TreeN.le_add_left N j
  rw [bdist_witness _ _ (nodup_ballL (j + N))
      (fun e he => realize_trunc_deep F (TreeN.lt_of_le_of_lt hNJ
        (match TreeN.le_or_lt (depth e) (j + N) with
         | Or.inl h => absurd ((mem_ballL _ e).mpr h) he
         | Or.inr h => h)))
      (fun e he => realize_trunc_deep F
        (match TreeN.le_or_lt (depth e) (j + N) with
         | Or.inl h => absurd ((mem_ballL _ e).mpr h) he
         | Or.inr h => h)),
    sumL_ballL_add, sumL_eq_zero (fun e he => by
      rw [realize_trunc, realize_trunc, decide_eq_true ((mem_ballL N e).mp he),
        decide_eq_true (TreeN.le_trans ((mem_ballL N e).mp he) hNJ), add_neg_cancel, abs_zero]),
    zero_add]
  refine sumL_congr fun e he => ?_
  obtain ⟨h1, h2⟩ := (mem_shellL N j).mp he
  rw [realize_trunc, realize_trunc, decide_eq_false (fun h => TreeN.not_lt_of_le h h1),
    decide_eq_true h2, ind_false, ind_true, zero_mul, one_mul, zero_add, abs_neg,
    abs_of_zero_le (F.nonneg e)]

/-- **A supplied rational tail modulus**: beyond depth `μ k` every finite deeper shell carries flow
at most `eps k`. -/
def RatTailMod (F : RatFlow b) (μ : TreeN → TreeN) : Prop :=
  ∀ k N j, PathLE (μ k) N → sumL (shellL b N j) F.fn ≤ eps k

/-- **The truncations form a Cauchy sequence with the supplied modulus.** -/
theorem trunc_cauchy (F : RatFlow b) {μ : TreeN → TreeN} (h : RatTailMod F μ) (k m n : TreeN)
    (hm : PathLE (μ k) m) (hn : PathLE (μ k) n) : bdist (truncPt F m) (truncPt F n) ≤ eps k := by
  cases TreeN.le_or_lt m n with
  | inl hmn =>
    obtain ⟨j, hj⟩ := TreeN.exists_of_le hmn
    rw [hj, TreeN.add_comm, trunc_dist]
    exact h k m j hm
  | inr hnm =>
    obtain ⟨j, hj⟩ := TreeN.exists_of_le (TreeN.le_of_lt hnm)
    rw [bdist_symm, hj, TreeN.add_comm, trunc_dist]
    exact h k n j hn

/-! ## B6. The first depth moment -/

/-- **The first depth moment** `Σ_v depth(v) · p(v)` of a rational point (witness independent). -/
def firstMoment (p : BaryPt b) : QStar := wsum p.coef.supp (fun v => depthQ v * p.coef.fn v)

theorem firstMoment_eqv {p q : BaryPt b} (h : BaryPt.Eqv p q) : firstMoment p = firstMoment q := by
  unfold firstMoment
  rw [wsum_witness2 (t := q.coef.supp) (fun x hx => by rw [p.coef.vanish x hx, mul_zero])
    (fun x hx => by rw [h x, q.coef.vanish x hx, mul_zero])]
  exact sumL_congr fun x _ => by rw [h x]

theorem sumL_shell_ecoord {u : Word (Child b)} {N : TreeN} (hu : PathLE (depth u) N) :
    sumL (shellL b TreeN.zero N) (ecoord u) = depthQ u := by
  rw [← sumL_sub_carrier (nodup_sufs u) (nodup_shellL _ _) (fun e he => by
      obtain ⟨hne, _⟩ := (mem_sufs e u).mp he
      refine (mem_shellL _ N).mpr ⟨depth_pos_of_ne hne, ?_⟩
      rw [TreeN.add_zero]
      exact TreeN.le_trans (flow_depth_le_of_mem_sufs he) hu)
      (fun e _ he => ecoord_not_mem he),
    sumL_congr (g := fun _ => (𝟙 : QStar)) (fun e he => ecoord_mem he)]
  exact sum_sufs_one u

/-- **B6. The finite first-moment identity**: for a point supported in depth `≤ N`, the finite edge
mass `Σ_{1 ≤ depth e ≤ N} realize p e` equals the first depth moment `Σ_v depth(v) · p(v)`. -/
theorem first_moment (p : BaryPt b) {N : TreeN} (hN : ∀ u, PathLT N (depth u) → p.coef.fn u = 𝟘) :
    sumL (shellL b TreeN.zero N) (realize p) = firstMoment p := by
  show sumL (shellL b TreeN.zero N) (fun e => sumL (dedupL p.coef.supp)
    (fun u => p.coef.fn u * ecoord u e)) = sumL (dedupL p.coef.supp) _
  rw [sumL_swap]
  refine sumL_congr fun u _ => ?_
  rw [sumL_mul_left, mul_comm]
  cases TreeN.le_or_lt (depth u) N with
  | inl h => rw [sumL_shell_ecoord h]
  | inr h => rw [hN u h, mul_zero, mul_zero]

theorem supp_depth_bound (q : BaryPt b) (u : Word (Child b))
    (hu : PathLT (maxDepth q.coef.supp) (depth u)) : q.coef.fn u = 𝟘 :=
  q.coef.vanish u fun h => TreeN.not_lt_of_le (depth_le_maxDepth _ u h) hu

/-- **The first moment is the distance to the root vertex**: `bdist δ_root p = Σ_v depth(v) p(v)`. -/
theorem bdist_root_eq_firstMoment (p : BaryPt b) :
    bdist (vertexPt []) p = firstMoment p := by
  have hN := supp_depth_bound p
  have hv : ∀ e, ¬ InL e (ballL b (maxDepth p.coef.supp)) → realize p e = 𝟘 := fun e he =>
    realize_deep_of_supp p hN (match TreeN.le_or_lt (depth e) (maxDepth p.coef.supp) with
      | Or.inl h => absurd ((mem_ballL _ e).mpr h) he
      | Or.inr h => h)
  rw [bdist_witness _ _ (nodup_ballL _) (fun e _ => flow_realize_root e) hv,
    sumL_congr (g := realize p) (fun e _ => by
      rw [flow_realize_root, zero_add, abs_neg, abs_of_zero_le (flow_realize_nonneg p e)]),
    ← first_moment p hN, ← TreeN.add_zero (maxDepth p.coef.supp), sumL_ballL_add, TreeN.add_zero]
  show realize p [] + 𝟘 + _ = _
  rw [realize_root_zero, zero_add, zero_add]

/-! ## A rational flow with infinite but summable support -/

/-- The geometric ray flow: value `2^{-n}` on the ray edge `c^n` (`n ≥ 1`), zero elsewhere. -/
def geoFn (c : Child b) : Word (Child b) → QStar
  | [] => 𝟘
  | d :: v => ind (onRay c (d :: v)) * eps (depth (d :: v))

theorem childQ_geo (c : Child b) (v : Word (Child b)) :
    childQ (geoFn c) v = ind (onRay c v) * eps (succ (depth v)) := by
  unfold childQ
  rw [sumC_congr (g := fun d => pt d c * (ind (onRay c v) * eps (succ (depth v)))) (fun d => by
    show ind (decide (d = c) && onRay c v) * eps (succ (depth v)) = _
    rw [ind_and, mul_assoc]
    show ind (decide (d = c)) * _ = pt d c * _
    rw [pt_comm]
    rfl)]
  exact sumC_pt_child c _

/-- **The geometric ray flow** (`b ≥ 1`, witnessed child `c`) is a rational flow. -/
def geoFlow (c : Child b) : RatFlow b where
  fn := geoFn c
  root_zero := rfl
  nonneg := fun e => match e with
    | [] => le_refl _
    | _ :: _ => mul_nonneg (ind_nonneg _) (eps_nonneg _)
  root_out := by
    rw [childQ_geo]
    show (𝟙 : QStar) * eps (succ TreeN.zero) ≤ 𝟙
    rw [one_mul]
    exact eps_le_one _
  flow_le := fun _ _ => by
    rw [childQ_geo]
    exact mul_le_mul_of_nonneg_left (ind_nonneg _) (eps_succ_le _)

theorem geoFn_chain (c : Child b) (n : TreeN) : geoFn c (chainW c (succ n)) = eps (succ n) := by
  show ind (onRay c (chainW c (succ n))) * eps (depth (chainW c (succ n))) = eps (succ n)
  rw [onRay_chainW, depth_chainW, ind_true, one_mul]

/-- Every level `n ≥ 1` of the geometric flow carries exactly `2^{-n}`. -/
theorem geo_level (c : Child b) (n : TreeN) : sumL (levelL b (succ n)) (geoFn c) = eps (succ n) := by
  have hmem : InL (chainW c (succ n)) (levelL b (succ n)) := (mem_levelL _ _).mpr (depth_chainW c _)
  rw [← sumL_sub_carrier (l := [chainW c (succ n)]) ⟨fun h => h, trivial⟩ (nodup_levelL _)
    (fun x hx => by cases hx with | inl e => rw [e]; exact hmem | inr h => exact h.elim)
    (fun x hx hnx => by
      cases x with
      | nil => exact absurd ((mem_levelL _ _).mp hx).symm (TreeN.succ_ne_zero n)
      | cons d w =>
        show ind (onRay c (d :: w)) * _ = 𝟘
        rw [onRay_false_of_level c ((mem_levelL _ _).mp hx) (fun e => hnx (Or.inl e)), ind_false,
          zero_mul])]
  show geoFn c (chainW c (succ n)) + 𝟘 = _
  rw [add_zero, geoFn_chain]

/-- The shell sums of the geometric flow telescope: `Σ_{N < depth ≤ j+N} = 2^{-N} − 2^{-(j+N)}`. -/
theorem geo_shell (c : Child b) (N : TreeN) : (j : TreeN) →
    sumL (shellL b N j) (geoFn c) = eps N + -eps (j + N)
  | [] => (add_neg_cancel _).symm
  | u :: j => by
    cases u
    show sumL (appL (shellL b N j) (levelL b (succ (j + N)))) (geoFn c) = eps N + -eps (succ (j + N))
    rw [sumL_appL, geo_shell c N j, geo_level, ← eps_succ_add (j + N), neg_add, add_assoc, add_assoc,
      neg_add_cancel, add_zero]

/-- **An explicit rational tail modulus** for the geometric flow (`k ↦ k`). -/
theorem geo_tailMod (c : Child b) : RatTailMod (geoFlow c) (fun k => k) := fun k N j hN => by
  show sumL (shellL b N j) (geoFn c) ≤ eps k
  rw [geo_shell]
  exact le_trans (flow_sub_eps_le N (j + N)) (eps_le_eps hN)

/-- The reconstructed weights of the geometric flow are positive on the whole ray (infinite
support): `weight(c^(n+1)) = 2^{-(n+2)}`. -/
theorem geo_weight_chain (c : Child b) (n : TreeN) :
    weightQ (geoFn c) (chainW c (succ n)) = eps (succ (succ n)) := by
  show geoFn c (chainW c (succ n)) + -childQ (geoFn c) (chainW c (succ n)) = _
  rw [childQ_geo, geoFn_chain, onRay_chainW, depth_chainW, ind_true, one_mul, eps_sub_succ]

theorem geo_weight_root (c : Child b) : weightQ (geoFn c) [] = eps (succ TreeN.zero) := by
  show 𝟙 + -childQ (geoFn c) [] = _
  rw [childQ_geo]
  show 𝟙 + -((𝟙 : QStar) * eps (succ TreeN.zero)) = _
  rw [one_mul, ← eps_zero (K := QStar), eps_sub_succ]




/-! ## Task 32A. A1 — edge coordinates as subtree masses -/

/-- The descendant test: the vertex `u` lies in the subtree hanging below the edge `e`. -/
def inSubtree (e u : Word (Child b)) : Bool := memB e (sufs u)

/-- `u` lies below the edge `e` iff `e` is a nonempty edge and `u = k ++ e` (children are prepended,
so the descendants of `e` are exactly its left extensions). -/
theorem inSubtree_iff (e u : Word (Child b)) :
    inSubtree e u = true ↔ e ≠ [] ∧ ∃ k, u = appL k e :=
  (memB_iff e (sufs u)).trans (mem_sufs e u)

/-- **A1. Subtree mass.**  The edge coordinate is the total barycentric mass of the vertices in the
subtree below the edge, summed over the support witness of `p`. -/
theorem realize_eq_subtree_mass (p : BaryPt b) (e : Word (Child b)) :
    realize p e = wsum p.coef.supp (fun u => ind (inSubtree e u) * p.coef.fn u) :=
  sumL_congr fun u _ => mul_comm (p.coef.fn u) (ind (inSubtree e u))

/-- **A1 (witness-free form).**  The same subtree mass over any duplicate-free list outside of which
`p` vanishes. -/
theorem realize_eq_subtree_mass_of_witness (p : BaryPt b) {l : List (Word (Child b))} (hl : NodupL l)
    (hv : ∀ x, ¬ InL x l → p.coef.fn x = 𝟘) (e : Word (Child b)) :
    realize p e = sumL l (fun u => ind (inSubtree e u) * p.coef.fn u) := by
  rw [realize_witness p hl hv e]
  exact sumL_congr fun u _ => mul_comm (p.coef.fn u) (ind (inSubtree e u))

/-! ## A4 — bounds on outgoing flows -/

/-- **A4.** Every total outgoing flow is nonnegative. -/
theorem realize_child_sum_nonneg (p : BaryPt b) (v : Word (Child b)) :
    𝟘 ≤ sumC b (fun c => realize p (c :: v)) :=
  sumC_nonneg b _ fun _ => flow_realize_nonneg p _

/-- **A4.** The outgoing flow of a nonroot vertex lies between `0` and its incoming flow, and the
root outflow lies between `0` and `1`. -/
theorem realize_out_bounds (p : BaryPt b) :
    (∀ v : Word (Child b), v ≠ [] →
      𝟘 ≤ sumC b (fun c => realize p (c :: v)) ∧ sumC b (fun c => realize p (c :: v)) ≤ realize p v) ∧
    (𝟘 ≤ sumC b (fun c => realize p [c]) ∧ sumC b (fun c => realize p [c]) ≤ 𝟙) :=
  ⟨fun v hv => ⟨realize_child_sum_nonneg p v, realize_child_sum_le p hv⟩,
    ⟨realize_child_sum_nonneg p [], realize_root_sum_le p⟩⟩

/-! ## A5 — invariance under extensional equality -/

/-- **A5.** The conservation identity is invariant under the extensional equality of barycentric
points: the coefficient of `p` and the edge coordinates of any extensionally equal `q` satisfy it. -/
theorem realize_flow_eqv {p q : BaryPt b} (h : BaryPt.Eqv p q) {v : Word (Child b)} (hv : v ≠ []) :
    realize q v = p.coef.fn v + sumC b (fun c => realize q (c :: v)) := by
  rw [← realize_eqv h v, sumC_congr (g := fun c => realize p (c :: v)) (fun c => (realize_eqv h _).symm)]
  exact realize_flow p hv

/-- **A5.** Root normalization is invariant under extensional equality. -/
theorem realize_root_flow_eqv {p q : BaryPt b} (h : BaryPt.Eqv p q) :
    (𝟙 : QStar) = p.coef.fn [] + sumC b (fun c => realize q [c]) := by
  rw [sumC_congr (g := fun c => realize p [c]) (fun c => (realize_eqv h _).symm)]
  exact realize_root_flow p

/-- **A5.** Extensionally equal points have the same flow and the same reconstructed weights. -/
theorem flowOfPt_eqv {p q : BaryPt b} (h : BaryPt.Eqv p q) (e : Word (Child b)) :
    (flowOfPt p).fn e = (flowOfPt q).fn e ∧ weightQ (realize p) e = weightQ (realize q) e := by
  refine ⟨realize_eqv h e, ?_⟩
  rw [weightQ_flowOfPt, weightQ_flowOfPt]
  exact h e

/-! ## B — finite level sums -/

/-- **The finite level flow** `Σ_{depth e = n} F e`, summed over the existing level enumeration
`Ground.levelL b n`. -/
def levelQ (F : Word (Child b) → QStar) (n : TreeN) : QStar := sumL (levelL b n) F

/-- **B1, B2.** The level enumeration is duplicate-free and contains exactly the words of depth `n`. -/
theorem levelL_nodup_complete (n : TreeN) :
    NodupL (levelL b n) ∧ ∀ v : Word (Child b), InL v (levelL b n) ↔ depth v = n :=
  ⟨nodup_levelL n, fun v => mem_levelL n v⟩

/-- **Enumeration independence**: the level flow is the sum over any duplicate-free enumeration of
the depth-`n` words. -/
theorem levelQ_enum_indep (F : Word (Child b) → QStar) (n : TreeN) {l : List (Word (Child b))}
    (hl : NodupL l) (hmem : ∀ v, InL v l ↔ depth v = n) : sumL l F = levelQ F n :=
  sumL_sub_carrier hl (nodup_levelL n) (fun v hv => (mem_levelL n v).mpr ((hmem v).mp hv))
    (fun v hv hnv => absurd ((hmem v).mpr ((mem_levelL n v).mp hv)) hnv)

/-- The next level flow is the total outgoing flow of the current level. -/
theorem levelQ_succ (F : Word (Child b) → QStar) (n : TreeN) :
    levelQ F (succ n) = sumL (levelL b n) (childQ F) :=
  sumL_levelL_succ F n

/-- The conservation inequality of a rational flow at an arbitrary nonroot vertex. -/
theorem RatFlow.out_le (F : RatFlow b) : {v : Word (Child b)} → v ≠ [] → childQ F.fn v ≤ F.fn v
  | [], h => absurd rfl h
  | c :: v, _ => F.flow_le c v

theorem levelQ_nonneg (F : RatFlow b) (n : TreeN) : 𝟘 ≤ levelQ F.fn n :=
  sumL_nonneg fun e _ => F.nonneg e

/-- **B3.** The total outgoing flow of a level (`n + 1 ≥ 1`) is bounded by its incoming flow. -/
theorem levelQ_succ_le (F : RatFlow b) (n : TreeN) :
    levelQ F.fn (succ (succ n)) ≤ levelQ F.fn (succ n) := by
  rw [levelQ_succ]
  exact sumL_le fun v hv => F.out_le (nonempty_of_level hv)

/-- **B4.** The first-level flow is at most `1`. -/
theorem levelQ_one_le (F : RatFlow b) : levelQ F.fn (succ TreeN.zero) ≤ 𝟙 := by
  rw [levelQ_succ]
  show childQ F.fn [] + 𝟘 ≤ 𝟙
  rw [add_zero]
  exact F.root_out

/-- Every level flow (depth `≥ 1`) is at most `1`. -/
theorem levelQ_le_one (F : RatFlow b) : (n : TreeN) → levelQ F.fn (succ n) ≤ 𝟙
  | [] => levelQ_one_le F
  | u :: n => by
    cases u
    exact le_trans (levelQ_succ_le F n) (levelQ_le_one F n)

/-- **B5 (one step).** Level conservation for a barycentric point: the flow into level `n + 1` is the
mass at level `n + 1` plus the flow into level `n + 2`. -/
theorem realize_level_conservation (p : BaryPt b) (n : TreeN) :
    levelQ (realize p) (succ n) =
      sumL (levelL b (succ n)) p.coef.fn + levelQ (realize p) (succ (succ n)) := by
  rw [levelQ_succ (realize p) (succ n), ← sumL_add]
  exact sumL_congr fun v hv => realize_flow p (nonempty_of_level hv)

/-- **B5 (telescoped across depths).** For every finite depth `N`, the barycentric mass at depths
`≤ N` plus the flow into level `N + 1` is exactly `1`. -/
theorem realize_mass_telescope (p : BaryPt b) (N : TreeN) :
    sumL (ballL b N) p.coef.fn + levelQ (realize p) (succ N) = 𝟙 := by
  have h := mass_identityQ (realize p) N
  rw [sumL_congr (g := p.coef.fn) (fun v _ => weightQ_flowOfPt p v)] at h
  rw [levelQ_succ]
  exact h

/-- **B5 (shell form).** Between depths `N + 1` and `j + N + 1` the level flow drops by exactly the
barycentric mass in the shell `N < depth ≤ j + N`. -/
theorem realize_shell_mass (p : BaryPt b) (N : TreeN) : (j : TreeN) →
    levelQ (realize p) (succ N) = sumL (shellL b N j) p.coef.fn + levelQ (realize p) (succ (j + N))
  | [] => (zero_add _).symm
  | u :: j => by
    cases u
    show levelQ (realize p) (succ N) =
      sumL (appL (shellL b N j) (levelL b (succ (j + N)))) p.coef.fn +
        levelQ (realize p) (succ (succ (j + N)))
    rw [realize_shell_mass p N j, realize_level_conservation p (j + N), sumL_appL, add_assoc]

/-- **B3/B4 for barycentric points.** -/
theorem realize_level_bounds (p : BaryPt b) (n : TreeN) :
    levelQ (realize p) (succ (succ n)) ≤ levelQ (realize p) (succ n) ∧
      levelQ (realize p) (succ TreeN.zero) ≤ 𝟙 :=
  ⟨levelQ_succ_le (flowOfPt p) n, levelQ_one_le (flowOfPt p)⟩

/-! ## C — truncation endpoints -/

/-- **C (N = 0).** The depth-`0` truncation of any rational flow is the root vertex. -/
theorem truncPt_zero_eqv (F : RatFlow b) :
    BaryPt.Eqv (truncPt F TreeN.zero) (vertexPt ([] : Word (Child b))) := fun v => by
  cases v with
  | nil =>
    show truncCoef F TreeN.zero [] = pt ([] : Word (Child b)) []
    rw [truncCoef_eq F (N := TreeN.zero) (v := []) rfl, pt_self]
    show 𝟙 + -childQ F.fn [] + childQ F.fn [] = 𝟙
    rw [add_assoc, neg_add_cancel, add_zero]
  | cons c w =>
    show truncCoef F TreeN.zero (c :: w) = pt ([] : Word (Child b)) (c :: w)
    have hne : (c :: w : Word (Child b)) ≠ [] := fun h => nomatch h
    rw [truncCoef_gt F (depth_pos_of_ne hne), pt_ne (fun h => hne h)]

/-- **C1–C3.** The truncated coefficients are nonnegative, sum to `1`, and vanish off the explicit
finite support `ballL b N`. -/
theorem truncPt_props (F : RatFlow b) (N : TreeN) :
    (∀ v, 𝟘 ≤ (truncPt F N).coef.fn v) ∧ sumL (ballL b N) (truncPt F N).coef.fn = 𝟙 ∧
      (∀ v, ¬ InL v (ballL b N) → (truncPt F N).coef.fn v = 𝟘) :=
  ⟨truncCoef_nonneg F N, truncCoef_total F N, truncCoef_vanish F N⟩

/-- **C6 (enumeration-independent form).**  For `N ≤ M`, the rational `L¹` distance between the
depth-`N` and depth-`M` truncations is the flow summed over any duplicate-free enumeration of the
edges of depth in `(N, M]`. -/
theorem trunc_dist_of_le (F : RatFlow b) {N M : TreeN} (h : PathLE N M) {l : List (Word (Child b))}
    (hl : NodupL l) (hmem : ∀ e, InL e l ↔ PathLT N (depth e) ∧ PathLE (depth e) M) :
    bdist (truncPt F N) (truncPt F M) = sumL l F.fn := by
  obtain ⟨j, hj⟩ := TreeN.exists_of_le h
  rw [hj, TreeN.add_comm] at hmem ⊢
  rw [trunc_dist]
  exact sumL_sub_carrier (nodup_shellL N j) hl (fun e he => (hmem e).mpr ((mem_shellL N j).mp he))
    (fun e he hne => absurd ((mem_shellL N j).mpr ((hmem e).mp he)) hne)

/-- Truncations at depths beyond the support of a finitely supported flow coincide. -/
theorem trunc_stable_of_finite (F : RatFlow b) {N : TreeN}
    (hF : ∀ e, PathLT N (depth e) → F.fn e = 𝟘) {M : TreeN} (h : PathLE N M) :
    bdist (truncPt F N) (truncPt F M) = 𝟘 := by
  obtain ⟨j, hj⟩ := TreeN.exists_of_le h
  rw [hj, TreeN.add_comm, trunc_dist]
  exact sumL_eq_zero fun e he => hF e ((mem_shellL N j).mp he).1


end SComplex

end LocalStar

end
