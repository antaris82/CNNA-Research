module

public import LocalStar.HistoryStarComposition
public import LocalStar.HistoryDuality
public import LocalStar.WiredBase

@[expose] public section

/-!
# Task 13 — interface retention versus elimination (Maps A, D, F, G, H)

The carrier is the fixed union carrier `UV b` of the stars at `v` and `w = c :: v` (`UOp b`).
The interface is the shared vertex `w = shared c = UV.mid c`.

**Map A (static control).** `static_composition_control` combines two existing theorems:
`FTree.glue_reduce_schur` (block composition, then elimination of the nonterminal interface
vertices) and `FTree.schur_order_independent` (any two valid schedules).  For a fixed union
network and a fixed nonempty terminal set, every admissible block/elimination schedule gives the
same final response.  Its hypotheses are exactly those of the two theorems.

**Map D (interface histories).**  The histories are stored latest first.
* `ifHistElim : K₀ → K₁ → K₂`: compose with `w` retained, then eliminate `w` harmonically.
* `ifHistDirect : K₀ → K₂`: eliminate in one step.

Both end in the same response `K₂`.  `K₂` is the free DtN response of the two-star tree with `w`
dropped (`interface_same_final`).
* `C₁₂(e_{c::c::v}, e_v) = −p + p·b` with `p = 1/(b+1)` (`C12_entry_rl`).
* `Σ_C(ifHistElim) ≠ Σ_C(ifHistDirect)` at `(e_{c::c::v}, e_v)`, for every arity with a child
  (`ifHist_sigma_ne`).  The difference is the second-order observable:
  `Ω(ifHistElim)(e_{c::c::v}, e_v) = 1 + p ≠ 0`, whereas `Ω(ifHistDirect) = 0`
  (`ifHistElim_omega_entry`, `ifHistDirect_omega`).  Stepwise elimination creates a NEW
  second-order observable that one-step elimination does not have.

**Schur reduction is not commutator-preserving** (§17).  `uschurAt c M` is the zero-extended
single-pivot elimination of `w`, with pivot `M(w,w)`; `uschurAt c K₁ = K₂`.
* `ucomm_pivot_zero`: for symmetric `X`, `Y` the pivot `[X,Y](w,w)` is `0`.  So the elimination
  of `w` from any commutator of responses (`C₁₀`, `C₂₀`, `C₁₂`, `Σ_C`, `Ω`) has a zero pivot:
  `Schur([X,Y])` is UNDEFINED; it is not zero.
* `schur_comm_incompatible`: the zero-extended restriction of `[K₁, K₀]` to the retained
  vertices differs from `[Schur K₁, Schur K₀] = [K₂, uschurAt c K₀]` at `(e_{c::c::v}, e_v)`.
  The values are `1` and `−p(b − 1) ≤ 0`.  The universal compatibility statement is REFUTED.

**Map F (longitudinal / transverse).**
* `comp_compF_tr`: compression to the first star of a transported local operator is the operator
  itself.  Its child block, longitudinal coupling `ltA` and transverse block `ttS` are PRESERVED
  (`transport_ltA`, `transport_ttS`).
* `C10_compress_not_rowZero`: the first-star compression of the composed commutator `C₁₀` does not
  have zero row sums.  So the hypothesis of the local decomposition `eq_zero_of_comp`, that a skew
  zero-row-sum operator is determined by its child block, fails.  The local longitudinal axis is
  not identified with any interface direction.

**Map G (alternating forms).** `uform C U V = ⟨U, C V⟩` on `UV b`.
* `uform_alt`, `uform_antisymm`: alternating for skew `C`.
* `uform_tr`: PRESERVED under the embedding (`= skewForm X (U∘F) (V∘F)`).
* `uform_degenerate`: if `C` annihilates constants, the constant potential is in the kernel of
  the form.  This holds for `C₁₀`, `C₂₀`, `C₁₂` and the two-star `Ω`s (`C10_const_kernel`, …), so
  none of these forms is symplectic on `UV b`.
* `starHist_form_opposite`: the forms of the two composition histories are opposite and differ.
  They depend on the history.

**Map H (complex structures).**
* `no_complex_of_const_kernel`: no operator annihilating constants squares to `−I` on `UV b`.
* `transported_histJ_sq`: the local historical complex structure `histJ i j` is PRESERVED by the
  embedding, on the compressed plane `span{e_i, e_j}`.
* `histJ_interface_no_descent`: for `i = c` (the interface child), the plane contains `e_w`.
  Removing the eliminated coordinate destroys `J² = −I`, and the Schur pivot `histJ c j (c,c)`
  is `0`.  The structure does not descend through interface elimination.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## Map A: the static control theorem -/

/-- **Static composition control.**  For a glued finite union network, block composition with
the interface retained followed by Schur elimination of the nonterminal interface vertices
equals direct elimination; any two valid direct schedules agree.  The hypotheses are those of
`FTree.glue_reduce_schur` and `FTree.schur_order_independent`; nothing is added. -/
theorem static_composition_control {T T₁ T₂ : FTree b} (G : FTree.GlueData T T₁ T₂)
    {B : Word (Child b) → Bool} (hB : T.BNonempty B)
    (hI : ∃ x, InL x T₁.verts ∧ InL x T₂.verts) {l : List (Word (Child b))} (hl : NodupL l)
    (hlI : ∀ x, InL x l ↔ InL x T₁.verts ∧ InL x T₂.verts ∧ B x = false)
    {l₁ l₂ l₀ l₀' : List (Word (Child b))}
    (h₁ : T₁.ValidSchedule (FTree.addL B l) l₁) (h₂ : T₂.ValidSchedule (FTree.addL B l) l₂)
    (h₀ : T.ValidSchedule B l₀) (h₀' : T.ValidSchedule B l₀') (x y : Word (Child b)) :
    FTree.schurSeq (fun u w => FTree.schurSeq T₁.lapT l₁ u w + FTree.schurSeq T₂.lapT l₂ u w) l x y =
        FTree.schurSeq T.lapT l₀ x y ∧
      FTree.schurSeq T.lapT l₀ x y = FTree.schurSeq T.lapT l₀' x y :=
  ⟨FTree.glue_reduce_schur G hB hI hl hlI h₁ h₂ h₀ x y,
    FTree.schur_order_independent T hB h₀ h₀' x y⟩

/-! ## Map D: interface retained versus eliminated -/

/-- `K₀ → K₁ → K₂` (latest first): retain the interface, then eliminate it. -/
def ifHistElim (c : Child b) : List (UOp b) := [K1 c, K0]

/-- `K₀ → K₂` (latest first): eliminate the interface in one step. -/
def ifHistDirect : List (UOp b) := [K0]

theorem K0_lm (d : Child b) : K0 (b := b) UV.left (UV.mid d) = -𝟙 := lapMat_center_leaf d

theorem K0_mm (d e : Child b) : K0 (b := b) (UV.mid d) (UV.mid e) = delta e 𝟙 d := lapMat_leaf_leaf d e

theorem K1_rm_sum (c : Child b) (f : Child b → QStar) :
    sumC b (fun d => K1 c (UV.right c) (UV.mid d) * f d) = -f c := by
  rw [sumC_congr (g := fun d => -(delta c 𝟙 d * f d)) (fun d => by rw [K1_rm, neg_mul]), sumC_neg,
    sumC_delta_mul]

theorem K1_rr_sum (c : Child b) (f : Child b → QStar) :
    sumC b (fun d => K1 c (UV.right c) (UV.right d) * f d) = f c := by
  rw [sumC_congr (g := fun d => delta d 𝟙 c * f d) (fun d => by rw [K1_rr]), sumC_delta_mul']

/-- **`C₁₂(e_{c::c::v}, e_v) = −p + p·b`** with `p = 1/(b+1)`. -/
theorem C12_entry_rl (c : Child b) :
    C12 c (UV.right c) UV.left =
      -inv (natCast (TreeN.succ b)) + -(-inv (natCast (TreeN.succ b)) * natCast b) := by
  show umul (K1 c) (K2 c) (UV.right c) UV.left + -umul (K2 c) (K1 c) (UV.right c) UV.left = _
  have a1 : umul (K1 c) (K2 c) (UV.right c) UV.left = -inv (pivot c) := by
    rw [umul_expand, K1_rl, zero_mul, zero_add, K1_rm_sum, K1_rr_sum, K2_right_left]
    show -K2 c (shared c) UV.left + -inv (pivot c) = -inv (pivot c)
    rw [K2_row_shared, neg_zero, zero_add]
  have a2 : umul (K2 c) (K1 c) (UV.right c) UV.left = -inv (pivot c) * natCast b := by
    rw [umul_expand, K2_right_left, K1_ll]
    have h1 : sumC b (fun d => K2 c (UV.right c) (UV.mid d) * K1 c (UV.mid d) UV.left) = 𝟘 :=
      sumC_eq_zero fun d => by rw [K2_right_mid, zero_mul]
    have h2 : sumC b (fun d => K2 c (UV.right c) (UV.right d) * K1 c (UV.right d) UV.left) = 𝟘 :=
      sumC_eq_zero fun d => by rw [K1_rl, mul_zero]
    rw [h1, h2, add_zero, add_zero]
  rw [a1, a2, pivot_eq]

theorem ifHistElim_sigma (c : Child b) (x y : UV b) :
    uSigma (K2 c) (ifHistElim c) x y = -C12 c x y + C10 c x y := by
  show ucomm (K2 c) (K1 c) x y + (ucomm (K1 c) K0 x y + 𝟘) = -C12 c x y + C10 c x y
  rw [add_zero, ucomm_antisymm]
  rfl

theorem ifHistDirect_sigma (c : Child b) (x y : UV b) :
    uSigma (K2 c) ifHistDirect x y = C20 c x y := by
  show ucomm (K2 c) K0 x y + 𝟘 = C20 c x y
  rw [add_zero]
  rfl

/-- One-step elimination has no second-order observable. -/
theorem ifHistDirect_omega (c : Child b) (x y : UV b) :
    uOmega (uIncs (K2 c) ifHistDirect) x y = 𝟘 := uOmega_single _ x y

theorem ifHistElim_omega (c : Child b) (x y : UV b) :
    uOmega (uIncs (K2 c) (ifHistElim c)) x y = -C12 c x y + C10 c x y + -C20 c x y := by
  have h := uSigma_increments (K2 c) (ifHistElim c) x y
  rw [ifHistElim_sigma] at h
  have h2 : ucomm (K2 c) (oldest (K2 c) (ifHistElim c)) x y = C20 c x y := rfl
  rw [h2] at h
  rw [h, add_comm (C20 c x y), add_assoc, add_neg_cancel, add_zero]

theorem inv_succ_pos (b : TreeN) : 𝟘 < inv (natCast (K := QStar) (TreeN.succ b)) :=
  inv_pos (natCast_pos (TreeN.zero_lt_succ b))

/-- **`Ω(K₀ → K₁ → K₂)(e_{c::c::v}, e_v) = 1 + 1/(b+1)`.** -/
theorem ifHistElim_omega_entry (c : Child b) :
    uOmega (uIncs (K2 c) (ifHistElim c)) (UV.right c) UV.left =
      𝟙 + inv (natCast (TreeN.succ b)) := by
  rw [ifHistElim_omega, C12_entry_rl, C10_entry, C20_entry]
  generalize inv (natCast (K := QStar) (TreeN.succ b)) = p
  rw [neg_mul, neg_neg, neg_add, neg_neg, add_right_comm p (-(p * natCast b)) 𝟙,
    add_assoc (p + 𝟙), neg_add_cancel, add_zero, add_comm]

theorem one_add_pos_ne_zero {p : QStar} (hp : 𝟘 < p) : 𝟙 + p ≠ 𝟘 := fun e =>
  lt_irrefl _ (lt_trans zero_lt_one (e ▸ lt_add_of_pos_right (x := 𝟙) hp))

theorem ifHistElim_omega_ne (c : Child b) :
    uOmega (uIncs (K2 c) (ifHistElim c)) (UV.right c) UV.left ≠ 𝟘 := by
  rw [ifHistElim_omega_entry]
  exact one_add_pos_ne_zero (inv_succ_pos b)

theorem eq_zero_of_add_right_eq {a x : QStar} (h : a + x = a) : x = 𝟘 := by
  have h2 : -a + (a + x) = -a + a := congrArg (fun z => -a + z) h
  rw [← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

/-- **Interface histories with the same final response have different `Σ_C`**, for every arity
with a child: `Σ_C(K₀ → K₁ → K₂) ≠ Σ_C(K₀ → K₂)` at `(e_{c::c::v}, e_v)`. -/
theorem ifHist_sigma_ne (c : Child b) :
    uSigma (K2 c) (ifHistElim c) (UV.right c) UV.left ≠
      uSigma (K2 c) ifHistDirect (UV.right c) UV.left := by
  intro e
  rw [uSigma_increments (K2 c) (ifHistElim c), uSigma_increments (K2 c) ifHistDirect,
    ifHistDirect_omega, add_zero] at e
  exact ifHistElim_omega_ne c (eq_zero_of_add_right_eq e)

/-! ## Schur reduction versus commutators (§17) -/

/-- Zero-extended single-pivot elimination of the interface `w` from an operator `M` on `UV b`,
with pivot `M(w,w)` (the same formula as `schur`/`K2`, for an arbitrary operator). -/
def uschurAt (c : Child b) (M : UOp b) : UOp b := fun x y =>
  (𝟙 + -eW c x) * ((𝟙 + -eW c y) *
    (M x y + -(M x (shared c) * (inv (M (shared c) (shared c)) * M (shared c) y))))

/-- The elimination of `w` from `K₁` is the existing `K₂`. -/
theorem uschurAt_K1 (c : Child b) (x y : UV b) : uschurAt c (K1 c) x y = K2 c x y := rfl

/-- Zero-extended restriction to the retained vertices (row and column of `w` removed). -/
def dropW (c : Child b) (M : UOp b) : UOp b := fun x y => (𝟙 + -eW c x) * ((𝟙 + -eW c y) * M x y)

theorem skew_diag_zero {C : UOp b} (h : UIsSkew C) (x : UV b) : C x x = 𝟘 :=
  eq_zero_of_eq_neg (h x x)

/-- **The Schur pivot of a commutator of responses vanishes**: for symmetric `X`, `Y`,
`[X,Y](w,w) = 0`, so harmonic elimination of `w` from `[X,Y]` is not defined. -/
theorem ucomm_pivot_zero {X Y : UOp b} (hX : UIsSymm X) (hY : UIsSymm Y) (c : Child b) :
    ucomm X Y (shared c) (shared c) = 𝟘 :=
  skew_diag_zero (ucomm_skew hX hY) _

/-- All composed-star historical operators have zero pivot at the interface. -/
theorem historical_pivots_zero (c : Child b) :
    C10 c (shared c) (shared c) = 𝟘 ∧ C20 c (shared c) (shared c) = 𝟘 ∧
      C12 c (shared c) (shared c) = 𝟘 ∧
      uOmega (uIncs (K1 c) (starHistL c)) (shared c) (shared c) = 𝟘 ∧
      uOmega (uIncs (K2 c) (ifHistElim c)) (shared c) (shared c) = 𝟘 := by
  have h10 := skew_diag_zero (C10_skew c) (shared c)
  have h20 := skew_diag_zero (C20_skew c) (shared c)
  have h12 := skew_diag_zero (C12_skew c) (shared c)
  refine ⟨h10, h20, h12, by rw [starHistL_omega]; exact h10, ?_⟩
  rw [ifHistElim_omega, h10, h20, h12, neg_zero, zero_add, add_zero]

theorem schurK0_left_left (c : Child b) : uschurAt c K0 UV.left UV.left = natCast b + -𝟙 := by
  show (𝟙 + -𝟘) * ((𝟙 + -𝟘) * (K0 UV.left UV.left + -(K0 UV.left (UV.mid c) *
    (inv (K0 (UV.mid c) (UV.mid c)) * K0 (UV.mid c) UV.left)))) = _
  rw [neg_zero, add_zero, one_mul, one_mul, K0_ll, K0_lm, K0_mm, delta_self, inv_one, one_mul,
    K0_ml, neg_mul_neg, mul_one]

theorem schurK0_right_row (c d : Child b) (y : UV b) : uschurAt c K0 (UV.right d) y = 𝟘 := by
  show (𝟙 + -𝟘) * ((𝟙 + -eW c y) * (K0 (UV.right d) y + -(K0 (UV.right d) (UV.mid c) *
    (inv (K0 (UV.mid c) (UV.mid c)) * K0 (UV.mid c) y)))) = 𝟘
  rw [K0_right_row, K0_right_row, zero_mul, neg_zero, add_zero, add_zero, mul_zero, mul_zero]

theorem dropW_right_left (c : Child b) (M : UOp b) : dropW c M (UV.right c) UV.left = M (UV.right c) UV.left := by
  show (𝟙 + -𝟘) * ((𝟙 + -𝟘) * M (UV.right c) UV.left) = _
  rw [neg_zero, add_zero, one_mul, one_mul]

/-- **Schur reduction does not commute with forming commutators** (counterexample, every arity
with a child).  The zero-extended restriction of `[K₁, K₀]` to the retained vertices has entry `1`
at `(e_{c::c::v}, e_v)`.  The commutator of the Schur complements `[Schur K₁, Schur K₀]` has entry
`−p(b − 1)` there, with `p = 1/(b+1)`, and this is `≤ 0`. -/
theorem schur_comm_incompatible (c : Child b) :
    dropW c (C10 c) (UV.right c) UV.left = 𝟙 ∧
      ucomm (uschurAt c (K1 c)) (uschurAt c K0) (UV.right c) UV.left =
        -inv (natCast (TreeN.succ b)) * (natCast b + -𝟙) ∧
      dropW c (C10 c) (UV.right c) UV.left ≠
        ucomm (uschurAt c (K1 c)) (uschurAt c K0) (UV.right c) UV.left := by
  have h1 : dropW c (C10 c) (UV.right c) UV.left = 𝟙 := by rw [dropW_right_left, C10_entry]
  have h2 : ucomm (uschurAt c (K1 c)) (uschurAt c K0) (UV.right c) UV.left =
      -inv (natCast (TreeN.succ b)) * (natCast b + -𝟙) := by
    rw [ucomm_congr_left _ (uschurAt_K1 c)]
    show umul (K2 c) (uschurAt c K0) (UV.right c) UV.left +
      -umul (uschurAt c K0) (K2 c) (UV.right c) UV.left = _
    have a2 : umul (uschurAt c K0) (K2 c) (UV.right c) UV.left = 𝟘 :=
      sumU_eq_zero fun z => by rw [schurK0_right_row, zero_mul]
    rw [a2, neg_zero, add_zero, umul_expand, K2_right_left, schurK0_left_left, pivot_eq]
    have h3 : sumC b (fun d => K2 c (UV.right c) (UV.mid d) * uschurAt c K0 (UV.mid d) UV.left) = 𝟘 :=
      sumC_eq_zero fun d => by rw [K2_right_mid, zero_mul]
    have h4 : sumC b (fun d => K2 c (UV.right c) (UV.right d) * uschurAt c K0 (UV.right d) UV.left) = 𝟘 :=
      sumC_eq_zero fun d => by rw [schurK0_right_row, mul_zero]
    rw [h3, h4, add_zero, add_zero]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, neg_mul]
  intro e
  have hb : 𝟘 ≤ natCast (K := QStar) b + -𝟙 := sub_nonneg_of_le (Wired.one_le_natCast (child_pos c))
  have hp : 𝟘 ≤ inv (natCast (K := QStar) (TreeN.succ b)) := le_of_lt (inv_succ_pos b)
  have hle : -(inv (natCast (K := QStar) (TreeN.succ b)) * (natCast b + -𝟙)) ≤ 𝟘 := by
    have := neg_le_neg (mul_nonneg hp hb)
    rw [neg_zero] at this
    exact this
  rw [← e] at hle
  exact not_lt_of_le hle zero_lt_one

/-! ## Map F: longitudinal and transverse sectors -/

/-- Compression to the first star of a transported operator is the operator itself. -/
theorem comp_compF_tr (X : Op b) : comp (compF (tr X)) = comp X :=
  funext fun i => funext fun j => tr_incL X (LV.leaf i) (LV.leaf j)

/-- **PRESERVED**: the longitudinal–transverse coupling of a transported local skew operator. -/
theorem transport_ltA (X : Op b) (i : Child b) : ltA (comp (compF (tr X))) i = ltA (comp X) i := by
  rw [comp_compF_tr]

/-- **PRESERVED**: the purely transverse block of a transported local skew operator. -/
theorem transport_ttS (X : Op b) (x : CV b) (i : Child b) :
    ttS (comp (compF (tr X))) x i = ttS (comp X) x i := by
  rw [comp_compF_tr]

/-- **LOST (for the composed commutator)**: the first-star compression of `C₁₀` does not have
zero row sums.  Its row sum at the interface child is `−b`.  The local theorem that a skew
zero-row-sum operator is determined by its child block (`eq_zero_of_comp`) therefore does not
apply, and the local longitudinal axis has no proved counterpart. -/
theorem C10_compress_not_rowZero (c : Child b) : ¬ RowZero (compF (C10 c)) := by
  intro h
  have e := act_comp_one (C10 c) (LV.leaf c)
  have e2 : act (compF (C10 c)) (fun _ => 𝟙) (LV.leaf c) = 𝟘 := by
    show sumV b (fun w => compF (C10 c) (LV.leaf c) w * 𝟙) = 𝟘
    rw [sumV_congr (fun w => mul_one _)]
    exact h _
  rw [e2] at e
  have e3 : uact (C10 c) oneL (UV.mid c) = 𝟘 := e.symm
  rw [C10_compress_const] at e3
  exact natCast_ne_zero_of_pos (child_pos c) (neg_eq_zero' e3)

/-! ## Map G: alternating forms on the common carrier -/

/-- The bilinear form `ω_C(U, V) = ⟨U, C V⟩` on `UV b`. -/
def uform (C : UOp b) (U V : UV b → QStar) : QStar := sumU b (fun x => U x * uact C V x)

theorem uform_expand (C : UOp b) (U V : UV b → QStar) :
    uform C U V = sumU b (fun x => sumU b (fun y => U x * (C x y * V y))) :=
  sumU_congr fun x => (sumU_mul_left (U x) (fun y => C x y * V y)).symm

/-- Antisymmetry of `ω_C` for skew `C`. -/
theorem uform_antisymm {C : UOp b} (hC : UIsSkew C) (U V : UV b → QStar) :
    uform C U V = -uform C V U := by
  rw [uform_expand, uform_expand C V U, sumU_swap, ← sumU_neg]
  refine sumU_congr fun y => ?_
  rw [← sumU_neg]
  refine sumU_congr fun x => ?_
  rw [hC x y, neg_mul, mul_neg, mul_comm (C y x) (V y), mul_left_comm, mul_comm (U x) (C y x)]

/-- **Alternating property**: `ω_C(U, U) = 0` for skew `C`. -/
theorem uform_alt {C : UOp b} (hC : UIsSkew C) (U : UV b → QStar) : uform C U U = 𝟘 :=
  eq_zero_of_eq_neg (uform_antisymm hC U U)

/-- **Degeneracy**: if `C` annihilates the constant potential `t`, then `t` lies in the kernel of
the form on both sides (for skew `C`). -/
theorem uform_degenerate {C : UOp b} (hC : UIsSkew C) {t : QStar}
    (h : ∀ x, uact C (fun _ => t) x = 𝟘) (U : UV b → QStar) :
    uform C U (fun _ => t) = 𝟘 ∧ uform C (fun _ => t) U = 𝟘 := by
  have h1 : uform C U (fun _ => t) = 𝟘 := sumU_eq_zero fun x => by rw [h x, mul_zero]
  refine ⟨h1, ?_⟩
  rw [uform_antisymm hC, h1, neg_zero]

/-- **PRESERVED under the embedding**: `ω_{tr X}(U, V) = ω_X(U ∘ F, V ∘ F)`. -/
theorem uform_tr (X : Op b) (U V : UV b → QStar) :
    uform (tr X) U V = skewForm X (fun a => U (incL a)) (fun a => V (incL a)) := by
  unfold uform
  rw [sumU_of_left (fun d => by rw [tr_restrict, mul_zero])]
  show sumV b (fun a => U (incL a) * uact (tr X) V (incL a)) =
    sumV b (fun a => U (incL a) * act X (fun a' => V (incL a')) a)
  exact sumV_congr fun a => by rw [tr_intertwine]

theorem uact_congr_op {C C' : UOp b} (h : ∀ x y, C x y = C' x y) (V : UV b → QStar) (x : UV b) :
    uact C V x = uact C' V x := by
  have e : C = C' := funext fun x => funext fun y => h x y
  rw [e]

theorem uact_zero_fun (C : UOp b) (x : UV b) : uact C (fun _ => 𝟘) x = 𝟘 :=
  sumU_eq_zero fun _ => mul_zero _

theorem uact_K0_const (c : Child b) (t : QStar) (x : UV b) : uact K0 (fun _ => t) x = 𝟘 := by
  rw [K0_eq_Lleft' c]
  cases x with
  | left => exact (uact_Lleft_incL c _ LV.center).trans (lap_const t LV.center)
  | mid d => exact (uact_Lleft_incL c _ (LV.leaf d)).trans (lap_const t _)
  | right d => exact uact_Lleft_right c d _

/-- The commutator of two operators annihilating constants annihilates constants. -/
theorem ucomm_const_kernel {X Y : UOp b} (hX : ∀ t x, uact X (fun _ => t) x = 𝟘)
    (hY : ∀ t x, uact Y (fun _ => t) x = 𝟘) (t : QStar) (x : UV b) :
    uact (ucomm X Y) (fun _ => t) x = 𝟘 := by
  rw [uact_ucomm]
  have e1 : uact Y (fun _ => t) = fun _ => 𝟘 := funext (hY t)
  have e2 : uact X (fun _ => t) = fun _ => 𝟘 := funext (hX t)
  rw [e1, e2, hX, hY, neg_zero, add_zero]

theorem C10_const_kernel (c : Child b) (t : QStar) (x : UV b) : uact (C10 c) (fun _ => t) x = 𝟘 :=
  ucomm_const_kernel (uact_K1_const c) (uact_K0_const c) t x

theorem C20_const_kernel (c : Child b) (t : QStar) (x : UV b) : uact (C20 c) (fun _ => t) x = 𝟘 :=
  ucomm_const_kernel (uact_K2_const c) (uact_K0_const c) t x

theorem C12_const_kernel (c : Child b) (t : QStar) (x : UV b) : uact (C12 c) (fun _ => t) x = 𝟘 :=
  ucomm_const_kernel (uact_K1_const c) (uact_K2_const c) t x

/-- **The composed-star alternating forms are degenerate** on `UV b`: the constant potential lies in
the kernel of `ω_{C₁₀}`, `ω_{C₂₀}`, `ω_{C₁₂}`.  So none of them is symplectic on the full carrier. -/
theorem composed_forms_degenerate (c : Child b) (U : UV b → QStar) :
    uform (C10 c) U (fun _ => 𝟙) = 𝟘 ∧ uform (C20 c) U (fun _ => 𝟙) = 𝟘 ∧
      uform (C12 c) U (fun _ => 𝟙) = 𝟘 :=
  ⟨(uform_degenerate (C10_skew c) (C10_const_kernel c 𝟙) U).1,
    (uform_degenerate (C20_skew c) (C20_const_kernel c 𝟙) U).1,
    (uform_degenerate (C12_skew c) (C12_const_kernel c 𝟙) U).1⟩

/-- Indicator of the vertex `v` (`UV.left`). -/
def indL : UV b → QStar
  | UV.left => 𝟙
  | UV.mid _ => 𝟘
  | UV.right _ => 𝟘

/-- Indicator of the vertex `c :: c :: v` (`UV.right c`). -/
def indR (c : Child b) : UV b → QStar
  | UV.left => 𝟘
  | UV.mid _ => 𝟘
  | UV.right d => delta c 𝟙 d

theorem uact_indL (C : UOp b) (x : UV b) : uact C indL x = C x UV.left := by
  show C x UV.left * 𝟙 + sumC b (fun d => C x (UV.mid d) * 𝟘) + sumC b (fun d => C x (UV.right d) * 𝟘) = _
  rw [sumC_eq_zero (fun _ => mul_zero _), sumC_eq_zero (fun _ => mul_zero _), add_zero, add_zero,
    mul_one]

theorem uform_indR_indL (C : UOp b) (c : Child b) : uform C (indR c) indL = C (UV.right c) UV.left := by
  show 𝟘 * uact C indL UV.left + sumC b (fun d => 𝟘 * uact C indL (UV.mid d)) +
    sumC b (fun d => delta c 𝟙 d * uact C indL (UV.right d)) = _
  rw [zero_mul, zero_add, sumC_eq_zero (fun _ => zero_mul _), zero_add, sumC_delta_mul, uact_indL]

/-- **History dependence of the alternating form**: the two composition histories of the same
final two-star network give opposite forms, with values `1 ≠ −1` on `(e_{c::c::v}, e_v)`. -/
theorem starHist_form_opposite (c : Child b) :
    (∀ U V, uform (uOmega (uIncs (K1 c) (starHistR c))) U V =
      -uform (uOmega (uIncs (K1 c) (starHistL c))) U V) ∧
      uform (uOmega (uIncs (K1 c) (starHistL c))) (indR c) indL = 𝟙 ∧
      uform (uOmega (uIncs (K1 c) (starHistR c))) (indR c) indL = -𝟙 := by
  refine ⟨fun U V => ?_, ?_, ?_⟩
  · unfold uform
    rw [← sumU_neg]
    refine sumU_congr fun x => ?_
    rw [uact_congr_op (fun s t => (starHistR_omega c s t).trans
      (congrArg Neg.neg (starHistL_omega c s t).symm)), ← mul_neg]
    refine congrArg (U x * ·) ?_
    show sumU b (fun y => -uOmega (uIncs (K1 c) (starHistL c)) x y * V y) = -sumU b _
    rw [← sumU_neg]
    exact sumU_congr fun y => neg_mul _ _
  · rw [uform_indR_indL, starHistL_omega, C10_entry]
  · rw [uform_indR_indL, starHistR_omega, C10_entry]

/-! ## Map H: complex structures -/

/-- **No complex structure on the full carrier** for an operator annihilating constants. -/
theorem no_complex_of_const_kernel {C : UOp b} (h : ∀ x, uact C (fun _ => 𝟙) x = 𝟘) :
    ¬ ∀ (U : UV b → QStar) x, uact C (uact C U) x = -U x := by
  intro hJ
  have e := hJ (fun _ => 𝟙) UV.left
  have h0 : uact C (fun _ => 𝟙) = fun _ => 𝟘 := funext h
  rw [h0, uact_zero_fun] at e
  exact one_ne_zero' (neg_eq_zero' e.symm)

/-- None of the composed-star historical operators is a complex structure on `UV b`. -/
theorem composed_no_complex (c : Child b) :
    (¬ ∀ (U : UV b → QStar) x, uact (C10 c) (uact (C10 c) U) x = -U x) ∧
      (¬ ∀ (U : UV b → QStar) x, uact (C20 c) (uact (C20 c) U) x = -U x) ∧
      (¬ ∀ (U : UV b → QStar) x, uact (C12 c) (uact (C12 c) U) x = -U x) :=
  ⟨no_complex_of_const_kernel (C10_const_kernel c 𝟙), no_complex_of_const_kernel (C20_const_kernel c 𝟙),
    no_complex_of_const_kernel (C12_const_kernel c 𝟙)⟩

/-- **PRESERVED by the embedding**: the local historical complex structure `histJ i j`
(`J² = −I` on `span{e_i, e_j}`) is recovered exactly from the transported commutator by
compression to the first star. -/
theorem transported_histJ_sq {i j : Child b} (hij : i ≠ j) (x : CV b)
    (hx : ∀ l, l ≠ i → l ≠ j → x l = 𝟘) (l : Child b) :
    cact (comp (compF (tr (comm (respR (pairSel i j)) (respR (single i))))))
      (cact (comp (compF (tr (comm (respR (pairSel i j)) (respR (single i)))))) x) l = -x l := by
  rw [comp_compF_tr]
  exact histJ_sq_ij hij x hx l

/-- Removal of a child coordinate (the zero-extended restriction to the other children). -/
def dropC (c : Child b) (M : COp b) : COp b := fun i j =>
  (𝟙 + -delta c 𝟙 i) * ((𝟙 + -delta c 𝟙 j) * M i j)

/-- An operator with a zero column at `c` squares to `0` on `e_c`, so it is a complex structure on
no invariant subspace containing `e_c`. -/
theorem no_complex_zero_col (M : COp b) (c : Child b) (h : ∀ i, M i c = 𝟘) :
    ¬ ∀ l, cact M (cact M (delta c 𝟙)) l = -delta c 𝟙 l := by
  intro hJ
  have e := hJ c
  have h0 : cact M (delta c 𝟙) = fun _ => 𝟘 := funext fun i => (cact_delta M c i).trans (h i)
  rw [h0, delta_self] at e
  have h1 : cact M (fun _ => 𝟘) c = 𝟘 := sumC_eq_zero fun _ => mul_zero _
  rw [h1] at e
  exact one_ne_zero' (neg_eq_zero' e.symm)

theorem dropC_col (c : Child b) (M : COp b) (i : Child b) : dropC c M i c = 𝟘 := by
  show (𝟙 + -delta c 𝟙 i) * ((𝟙 + -delta c 𝟙 c) * M i c) = 𝟘
  rw [delta_self, add_neg_cancel, zero_mul, mul_zero]

/-- **Failure to descend through interface elimination.**  Take the local historical complex
structure at the interface child `c` (`w = c :: v`), with `j ≠ c`:
* it satisfies `J² = −I` on `span{e_c, e_j}`;
* its Schur pivot `J(c,c)` is `0`, so harmonic elimination of `c` is not defined;
* after removing the eliminated coordinate, `J² = −I` fails on every invariant subspace that
  contains `e_c`. -/
theorem histJ_interface_no_descent {c j : Child b} (hcj : c ≠ j) :
    (∀ x : CV b, (∀ l, l ≠ c → l ≠ j → x l = 𝟘) → ∀ l, cact (histJ c j) (cact (histJ c j) x) l = -x l) ∧
      histJ c j c c = 𝟘 ∧
      ¬ ∀ l, cact (dropC c (histJ c j)) (cact (dropC c (histJ c j)) (delta c 𝟙)) l = -delta c 𝟙 l := by
  refine ⟨fun x hx l => histJ_sq_ij hcj x hx l, ?_, no_complex_zero_col _ c (dropC_col c _)⟩
  exact eq_zero_of_eq_neg (comm_skew (respR_symm _) (respR_symm _) (LV.leaf c) (LV.leaf c))

end LocalStar
end
