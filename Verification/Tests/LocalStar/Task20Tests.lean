module

public import LocalStar.StarSimplex
public import LocalStar.TreeStars
public import LocalStar.TwoStarSimplex

@[expose] public section

/-!
# Task 20 — kernel-checked controls C1–C12 and edge cases

Concrete instances (arities one, two and four; root and nonroot centers; two subtrees with
different anchors; two elimination schedules) of the universal statements of
`ResponseGramGeometry`, `ResponseCoordGeometry`, `StarSimplex` and `TwoStarSimplex`.  They are
regression evidence and do not replace the universal theorems.
-/

open CSR CRing TField TOField FinSum ListOps
open LocalStar.Ground (Terminals)

namespace LocalStar.Task20Tests

open FTree

/-! ## Alphabets -/

abbrev three : TreeN := TreeN.succ TreeN.two
abbrev four : TreeN := TreeN.succ three

def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩
def h2 : Child four := ⟨TreeN.two, by decide⟩
def h3 : Child four := ⟨three, by decide⟩

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩

/-- The full selection of children. -/
abbrev allSel {b : TreeN} : Child b → Bool := fun _ => true

/-- The boundary "all leaves, center eliminated" of the local star. -/
def leavesOnly {b : TreeN} : LV b → Bool
  | LV.center => false
  | LV.leaf _ => true

theorem natCast_four_ne_one : natCast (K := QStar) four ≠ 𝟙 := by
  intro h
  have e : 𝟙 + natCast (K := QStar) three = 𝟙 + 𝟘 := by rw [add_zero]; exact h
  exact natCast_succ_ne_zero TreeN.two (add_left_cancel e)

/-! ## C1. The isolated four-child star: `Λ₄ = I₄ − J₄/4` -/

theorem c1_lambda4 (i j : Child four) :
    respP allSel (LV.leaf i) (LV.leaf j) = delta j 𝟙 i + -inv (natCast (K := QStar) four) := by
  rw [respP_leaf_leaf, ind_true, one_mul, one_mul, card_all_succ]

/-- `Λ₄` is the actual DtN response of the local four-star with all leaves retained. -/
theorem c1_dtn (i j : Child four) :
    dtnMat leavesOnly (LV.leaf i) (LV.leaf j) = delta j 𝟙 i + -inv (natCast (K := QStar) four) := by
  rw [dtnMat_center_eliminated rfl]
  exact c1_lambda4 i j

/-! ## C2. Four-leaf pair resistance `2` -/

theorem c2_measured : MeasuredR (respP (b := four) allSel) (LV.leaf h0) (LV.leaf h1) (𝟙 + 𝟙) :=
  measured_P_leaf_leaf rfl rfl (by decide)

theorem c2_word_root : globalR [h0] [h1] = 𝟙 + 𝟙 := child_globalR [] (by decide)

theorem c2_word_nonroot : globalR [h0, h2] [h1, h2] = 𝟙 + 𝟙 := child_globalR [h2] (by decide)

/-! ## C3. Four-leaf reference Gram: diagonal `2`, off-diagonal `1` -/

theorem c3_diag (v : Word (Child four)) : gramG (h0 :: v) (h1 :: v) (h1 :: v) = 𝟙 + 𝟙 := by
  rw [child_gram v (by decide) (by decide), delta_self]

theorem c3_off (v : Word (Child four)) : gramG (h0 :: v) (h1 :: v) (h2 :: v) = 𝟙 := by
  rw [child_gram v (by decide) (by decide), delta_ne 𝟙 (by decide), zero_add]

theorem c3_ref (v : Word (Child four)) : gramG (h0 :: v) (h0 :: v) (h2 :: v) = 𝟘 :=
  gramG_ref_left _ _

/-- Measured from the response `Λ₄` itself (Gram recovered by measurement of the operator). -/
theorem c3_measured {r1 r2 r3 : QStar}
    (m1 : MeasuredR (respP (b := four) allSel) (LV.leaf h1) (LV.leaf h0) r1)
    (m2 : MeasuredR (respP (b := four) allSel) (LV.leaf h2) (LV.leaf h0) r2)
    (m3 : MeasuredR (respP (b := four) allSel) (LV.leaf h1) (LV.leaf h2) r3) : polar r1 r2 r3 = 𝟙 :=
  gram_P_offdiag rfl rfl rfl (by decide) (by decide) (by decide) m1 m2 m3

/-! ## C4. Positive definiteness of the `3 × 3` reference Gram; tetrahedron -/

theorem c4_pos (v : Word (Child four)) (a : Child four → QStar) (ha : a h1 ≠ 𝟘) :
    𝟘 < sumC four (fun i => ind (!decide (i = h0)) * a i * sumC four (fun j =>
      gramG (h0 :: v) (i :: v) (j :: v) * (ind (!decide (j = h0)) * a j))) :=
  child_gram_pos v h0 a (by decide) ha

/-- The four children are affinely independent: the three directions relative to `h0 :: v` are
linearly independent (affine dimension three), at the root and at a nonroot center. -/
theorem c4_tetrahedron_root (mu : Child four → QStar) (hmu0 : mu h0 = 𝟘)
    (h : ∀ e, sumC four (fun i => mu i * dcoord [h0] [i] e) = 𝟘) : ∀ i, mu i = 𝟘 :=
  child_dcoord_indep [] h0 mu hmu0 h

theorem c4_tetrahedron_nonroot (mu : Child four → QStar) (hmu0 : mu h0 = 𝟘)
    (h : ∀ e, sumC four (fun i => mu i * dcoord [h0, h3] [i, h3] e) = 𝟘) : ∀ i, mu i = 𝟘 :=
  child_dcoord_indep [h3] h0 mu hmu0 h

/-! ## C5. Two-star clique at `b = 4`: `K₅` with pair conductance `1/5` (versus `1/4`) -/

theorem c5_pivot (c : Child four) : pivot c = natCast (TreeN.succ four) := pivot_eq c

theorem c5_clique (c : Child four) {x y : UV four} (hx : IsNbr x) (hy : IsNbr y) (hxy : x ≠ y) :
    K2 c x y = -inv (natCast (K := QStar) (TreeN.succ four)) :=
  clique_conductance c x y hx hy hxy

theorem c5_isolated : pivotElim lapMat LV.center (LV.leaf h0) (LV.leaf h1) =
    -inv (natCast (K := QStar) four) := isolated_clique (by decide)

theorem c5_differ : inv (natCast (K := QStar) (TreeN.succ four)) ≠ inv (natCast four) :=
  pivot_conductances_differ (natCast_succ_ne_zero three)

/-- The principal block of `K₂` on the five neighbours is not the complete `K₅` response. -/
theorem c5_block_not_free (c : Child four) : K2 c UV.left UV.left ≠ K3 c UV.left UV.left :=
  K2_block_ne_K3 c natCast_four_ne_one

/-- After the valid reduction of the pendant leaves, the five-terminal response is `I − J/5`. -/
theorem c5_complete (c : Child four) {x y : UV four} (hx : IsNbr x) (hy : IsNbr y) :
    K3 c x y = respP allSel (LV.leaf (nbrLabel x)) (LV.leaf (nbrLabel y)) :=
  K3_eq_isolated c hx hy

/-! ## C6–C8. The five neighbours: resistance `2`, Gram `I₄ + J₄`, positive definite -/

theorem c6_root (c : Child four) {x y : UV four} (hx : IsNbr x) (hy : IsNbr y) (hxy : x ≠ y) :
    globalR (uembed [] c x) (uembed [] c y) = 𝟙 + 𝟙 := nbr_globalR [] c hx hy hxy

theorem c6_nonroot (c : Child four) {x y : UV four} (hx : IsNbr x) (hy : IsNbr y) (hxy : x ≠ y) :
    globalR (uembed [h3] c x) (uembed [h3] c y) = 𝟙 + 𝟙 := nbr_globalR [h3] c hx hy hxy

theorem c6_distinct (v : Word (Child four)) (c : Child four) :
    uembed v c UV.left ≠ uembed v c (UV.right h0) := nbr_addr_distinct v c (fun e => nomatch e)

theorem c7_diag (v : Word (Child four)) (c : Child four) :
    gramG v (h1 :: c :: v) (h1 :: c :: v) = 𝟙 + 𝟙 := by
  rw [nbr_gram, delta_self]

theorem c7_off (v : Word (Child four)) (c : Child four) :
    gramG v (h1 :: c :: v) (h2 :: c :: v) = 𝟙 := by
  rw [nbr_gram, delta_ne 𝟙 (by decide), zero_add]

theorem c8_pos (v : Word (Child four)) (c : Child four) (a : Child four → QStar) (ha : a h2 ≠ 𝟘) :
    𝟘 < sumC four (fun d => a d * sumC four (fun e => gramG v (d :: c :: v) (e :: c :: v) * a e)) :=
  nbr_gram_pos v c a ha

/-- Affine dimension four: the four directions relative to the parent are independent. -/
theorem c8_four_simplex (v : Word (Child four)) (c : Child four) (mu : Child four → QStar)
    (h : ∀ e, sumC four (fun d => mu d * dcoord v (d :: c :: v) e) = 𝟘) : ∀ d, mu d = 𝟘 :=
  nbr_dcoord_indep v c mu h

/-! ## C9. `Λ₄ → Λ₃` by valid Schur elimination, not by principal restriction -/

theorem c9_schur (u w : LV four) :
    pivotElim (respP allSel) (LV.leaf h3) u w = respP (removeSel allSel h3) u w :=
  pivotElim_respP (A := allSel) (l := h3) (m := h0) rfl rfl (by decide) u w

theorem c9_card : card (K := QStar) four (removeSel allSel h3) = natCast three := by
  have e := card_remove (b := four) allSel (j := h3) rfl
  rw [card_all_succ] at e
  have e2 : card (K := QStar) four (removeSel allSel h3) + 𝟙 = natCast three + 𝟙 := by
    rw [e, add_comm]
    rfl
  exact add_right_cancel e2

theorem c9_lambda3 {i j : Child four} (hi : i ≠ h3) (hj : j ≠ h3) :
    pivotElim (respP allSel) (LV.leaf h3) (LV.leaf i) (LV.leaf j) =
      delta j 𝟙 i + -inv (natCast (K := QStar) three) := by
  rw [c9_schur, respP_leaf_leaf, removeSel_ne allSel hi, removeSel_ne allSel hj, ind_true, one_mul,
    one_mul, c9_card]

theorem c9_not_restriction :
    respP allSel (LV.leaf h0) (LV.leaf h1) ≠
      pivotElim (respP allSel) (LV.leaf h3) (LV.leaf h0) (LV.leaf h1) :=
  restriction_ne_schur rfl rfl rfl (by decide) (by decide) (by decide)

/-! ## C10. Common-terminal Gram compatibility between two finite subtrees -/

/-- The root-anchored hull of the three children of `[h3]`. -/
def hullThree : FTree four := hullOf [[h0, h3], [h1, h3], [h2, h3]] ⟨[h0, h3], Or.inl rfl⟩

theorem c10_compat :
    gramRef (starTree [h3]) [h0, h3] [h1, h3] [h2, h3] = gramRef hullThree [h0, h3] [h1, h3] [h2, h3] :=
  gramRef_independent _ _ (Or.inr ((inL_children [h3] _).mpr ⟨h0, rfl⟩))
    (Or.inr ((inL_children [h3] _).mpr ⟨h1, rfl⟩)) (Or.inr ((inL_children [h3] _).mpr ⟨h2, rfl⟩))
    (hullOf_contains _ _ (Or.inl rfl)) (hullOf_contains _ _ (Or.inr (Or.inl rfl)))
    (hullOf_contains _ _ (Or.inr (Or.inr (Or.inl rfl))))

theorem c10_value : gramRef hullThree [h0, h3] [h1, h3] [h2, h3] = 𝟙 := by
  rw [← gramG_eq_gramRef hullThree (hullOf_contains _ _ (Or.inl rfl))
    (hullOf_contains _ _ (Or.inr (Or.inl rfl))) (hullOf_contains _ _ (Or.inr (Or.inr (Or.inl rfl))))]
  exact c3_off [h3]

/-! ## C11. Reference-change consistency -/

theorem c11_change (v : Word (Child four)) :
    gramG (h1 :: v) (h2 :: v) (h3 :: v) = gramG (h0 :: v) (h2 :: v) (h3 :: v) +
      -gramG (h0 :: v) (h2 :: v) (h1 :: v) + -gramG (h0 :: v) (h1 :: v) (h3 :: v) +
      gramG (h0 :: v) (h1 :: v) (h1 :: v) := gramG_change_ref _ _ _ _

theorem c11_matrices_differ (v : Word (Child four)) :
    gramG (h0 :: v) (h1 :: v) (h1 :: v) ≠ gramG (h1 :: v) (h1 :: v) (h1 :: v) := by
  rw [c3_diag, gramG_ref_left]
  exact two_ne_zero'

theorem c11_same_distances (v : Word (Child four)) :
    gramG (h0 :: v) (h1 :: v) (h1 :: v) + gramG (h0 :: v) (h2 :: v) (h2 :: v) +
        -((𝟙 + 𝟙) * gramG (h0 :: v) (h1 :: v) (h2 :: v)) =
      gramG (h3 :: v) (h1 :: v) (h1 :: v) + gramG (h3 :: v) (h2 :: v) (h2 :: v) +
        -((𝟙 + 𝟙) * gramG (h3 :: v) (h1 :: v) (h2 :: v)) := gram_same_distances _ _ _ _

/-! ## C12. Equal final geometry under two valid Schur schedules -/

/-- `B = {[h0], [h1], [h2], []}`. -/
def termB : Terminals four :=
  ⟨[[h0], [h1], [h2], []],
    ⟨fun h => by
      rcases h with e | e | e | e
      · exact (by decide : ([h0] : Word (Child four)) ≠ [h1]) e
      · exact (by decide : ([h0] : Word (Child four)) ≠ [h2]) e
      · exact nomatch e
      · exact e,
     ⟨fun h => by
      rcases h with e | e | e
      · exact (by decide : ([h1] : Word (Child four)) ≠ [h2]) e
      · exact nomatch e
      · exact e,
      ⟨fun h => by
        rcases h with e | e
        · exact nomatch e
        · exact e, fun h => h, trivial⟩⟩⟩,
    ⟨[h0], Or.inl rfl⟩⟩

/-- `C = {[h0], [h1]}`. -/
def termC : Terminals four :=
  ⟨[[h0], [h1]],
    ⟨fun h => by
      rcases h with e | e
      · exact (by decide : ([h0] : Word (Child four)) ≠ [h1]) e
      · exact e, fun h => h, trivial⟩,
    ⟨[h0], Or.inl rfl⟩⟩

theorem incl_CB : TermIncl termC termB := fun x hx => by
  rcases hx with e | e | e
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  · exact e.elim

theorem sched_iff (x : Word (Child four)) :
    (x = [h2] ∨ x = []) ↔ (InL x termB.list ∧ ¬ InL x termC.list) := by
  constructor
  · intro h
    rcases h with e | e
    · refine ⟨Or.inr (Or.inr (Or.inl e)), fun hc => ?_⟩
      rw [e] at hc
      rcases hc with e' | e' | e'
      · exact (by decide : ([h2] : Word (Child four)) ≠ [h0]) e'
      · exact (by decide : ([h2] : Word (Child four)) ≠ [h1]) e'
      · exact e'
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl e))), fun hc => ?_⟩
      rw [e] at hc
      rcases hc with e' | e' | e'
      · exact nomatch e'
      · exact nomatch e'
      · exact e'
  · intro ⟨hb, hc⟩
    rcases hb with e | e | e | e | e
    · exact (hc (Or.inl e)).elim
    · exact (hc (Or.inr (Or.inl e))).elim
    · exact Or.inl e
    · exact Or.inr e
    · exact e.elim

theorem sched₁ : RefSchedule termB termC [[h2], []] :=
  ⟨⟨fun h => by
      rcases h with e | e
      · exact nomatch e
      · exact e, fun h => h, trivial⟩,
   fun x => by
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (sched_iff x)
    · rcases h with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact e.elim
    · rcases h with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)⟩

theorem sched₂ : RefSchedule termB termC [[], [h2]] :=
  ⟨⟨fun h => by
      rcases h with e | e
      · exact nomatch e
      · exact e, fun h => h, trivial⟩,
   fun x => by
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (sched_iff x)
    · rcases h with e | e | e
      · exact Or.inr e
      · exact Or.inl e
      · exact e.elim
    · rcases h with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e⟩

/-- The two schedules give the same reduced response on `C` (it is the free response on `C`). -/
theorem c12_same_response (x y : Word (Child four)) :
    schurSeq (freeResp termB) [[h2], []] x y = schurSeq (freeResp termB) [[], [h2]] x y :=
  freeResp_refine_order incl_CB sched₁ sched₂ x y

theorem pair_sched (l : List (Word (Child four))) (hl : RefSchedule termB termC l) :
    PairSchedule termB [h0] [h1] l := by
  refine ⟨hl.1, fun x => (hl.2 x).trans ⟨fun ⟨hb, hc⟩ => ⟨hb, fun e => hc (Or.inl e),
    fun e => hc (Or.inr (Or.inl e))⟩, fun ⟨hb, h0', h1'⟩ => ⟨hb, fun hc => ?_⟩⟩⟩
  rcases hc with e | e | e
  · exact h0' e
  · exact h1' e
  · exact e

/-- Both schedules recover the same resistance `globalR [h0] [h1] = 2` from the response. -/
theorem c12_same_resistance :
    inv (schurSeq (freeResp termB) [[h2], []] [h0] [h0]) = 𝟙 + 𝟙 ∧
      inv (schurSeq (freeResp termB) [[], [h2]] [h0] [h0]) = 𝟙 + 𝟙 := by
  refine ⟨?_, ?_⟩
  · rw [recover_resistance (B := termB) (p := [h0]) (q := [h1]) (Or.inl rfl) (Or.inr (Or.inl rfl)) (pair_sched _ sched₁)]
    exact c2_word_root
  · rw [recover_resistance (B := termB) (p := [h0]) (q := [h1]) (Or.inl rfl) (Or.inr (Or.inl rfl)) (pair_sched _ sched₂)]
    exact c2_word_root

/-! ## Edge cases: arities one and two; singleton boundary -/

/-- `b = 1`: the `1 × 1` neighbour Gram is `[2]`. -/
theorem b1_nbr_gram (v : Word (Child TreeN.one)) :
    gramG v (u1 :: u1 :: v) (u1 :: u1 :: v) = 𝟙 + 𝟙 := by
  rw [nbr_gram, delta_self]

/-- `b = 1`: the induced pair conductance is `1/2`. -/
theorem b1_clique (c : Child TreeN.one) :
    K2 c UV.left (UV.right u1) = -inv (natCast (K := QStar) TreeN.two) :=
  clique_conductance c _ _ trivial trivial (fun e => nomatch e)

/-- `b = 1`: there are no pendant leaves, so the principal neighbour block of `K₂` already is the
complete two-terminal response (the hypothesis `b ≠ 1` of `K2_block_ne_K3` is necessary). -/
theorem b1_block_free (c : Child TreeN.one) : K2 c UV.left UV.left = K3 c UV.left UV.left := by
  rw [K3_left_left_eq, natCast_one, add_neg_cancel, neg_zero, add_zero]

/-- `b = 2`: two children, resistance `2`, `1 × 1` Gram `[2]` relative to the other child. -/
theorem b2_child (v : Word (Child TreeN.two)) :
    globalR (d0 :: v) (d1 :: v) = 𝟙 + 𝟙 ∧ gramG (d0 :: v) (d1 :: v) (d1 :: v) = 𝟙 + 𝟙 := by
  refine ⟨child_globalR v (by decide), ?_⟩
  rw [child_gram v (by decide) (by decide), delta_self]

/-- `b = 2`: the three neighbours of `w` form a regular triangle (`I₂ + J₂`). -/
theorem b2_nbr (v : Word (Child TreeN.two)) (c : Child TreeN.two) :
    gramG v (d0 :: c :: v) (d1 :: c :: v) = 𝟙 ∧ K2 c UV.left UV.left ≠ K3 c UV.left UV.left := by
  refine ⟨by rw [nbr_gram, delta_ne 𝟙 (by decide), zero_add], K2_block_ne_K3 c fun h => ?_⟩
  have e : 𝟙 + natCast (K := QStar) TreeN.one = 𝟙 + 𝟘 := by rw [add_zero]; exact h
  exact natCast_succ_ne_zero TreeN.zero (add_left_cancel e)

/-- Singleton boundary: zero response, trivial geometry. -/
theorem singleton_control (x y : Word (Child four)) :
    freeResp (singleTerm [h0]) x y = 𝟘 ∧ globalR [h0] [h0] = 𝟘 ∧ gramG [h0] [h0] [h0] = 𝟘 :=
  singleton_geometry [h0] x y

/-- N1 at `b = 4`. -/
theorem n1_control : gramG [h0] [] [] ≠ gramG [h0, h0] [] [] :=
  (reference_outside_not_determined h0).2

/-- N7 at `b = 4`. -/
theorem n7_control : globalR [] [h0] = globalR [] [h1] ∧ ([h0] : Word (Child four)) ≠ [h1] :=
  ⟨(metric_does_not_fix_placement (by decide : h0 ≠ h1)).1,
   (metric_does_not_fix_placement (by decide : h0 ≠ h1)).2.2.1⟩

end LocalStar.Task20Tests
end
