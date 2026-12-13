module

public import LocalStar.LocalHistory
public import LocalStar.TreeCompose
public import LocalStar.TreeStars
public import LocalStar.TwoStarComm

@[expose] public section

/-!
# Task 11 — composition, interface and Schur-elimination histories

**Composition order of two adjacent stars** (`compose_*`, first nontrivial global example).
On the explicit union carrier `UV b` of the stars at `v` and `w = c :: v`:
history `α : L_left → K₁` (left star first) and history `β : L_right → K₁` (right star first).
Same primitive union network, same Laplacian `K₁ = L_left + L_right`, same final responses; the
intermediate responses differ, and the step commutators are exact negatives,
`[K₁, L_left] = [L_right, L_left] = C₁₀ ≠ 0` and `[K₁, L_right] = −C₁₀`.

**Interface histories.**  `α : K₀ → K₁ → K₂` (interface `w` retained, then eliminated) and
`β : K₀ → K₂` (eliminated in one step) end in the same response `K₂` (the DtN response of the
two-star tree with `w` dropped, `twoStar_shared_elim`), but their first skew data differ:
`C₁₀(e_{c::c::v}, e_v) = 1` while `C₂₀(e_{c::c::v}, e_v) = −b/(b+1)` (`interface_first_ne`).  At
`b = 1` (where `C₁₂ = 0`) the aggregates also differ.  None of these statements contradicts the
existing non-transport results: `C₁₀`, `C₂₀` are not transported local operators.

**Schur schedules on a local star** (`schedule_*`).  Final terminal set `A` (center eliminated),
two schedules through different intermediate terminal sets:
`α : all → {r} ∪ A → A` with responses `R_all, R_A, P_A`;
`β : all → leaves → A` with responses `R_all, P_all, P_A`.
Final responses agree (the same direct DtN response; stepwise Schur equals direct DtN by
`FTree.schurSeq_dtn` / `stepwise_eq_direct`), but the intermediate responses differ and
`Σ_C(α) = [R_A, R_all] ≠ 0` (for `∅ ≠ A ≠ all`) whereas `Σ_C(β) = 0`.  Final Schur order
independence therefore does **not** extend to intermediate commutator data.

**Mandatory static control** (`attach_dtn_invariant`): attaching a finite unit-edge subtree at a
non-terminal vertex `p` (interface exactly `{p}`, no terminal in the attached block, all new
vertices harmonic interior) leaves the DtN response unchanged.  Grounded or wired extensions are
not covered.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## Bilinearity of the union-carrier commutator -/

theorem umul_add_left (X Y Z : UOp b) (x y : UV b) :
    umul (fun s t => X s t + Y s t) Z x y = umul X Z x y + umul Y Z x y := by
  show sumU b (fun z => (X x z + Y x z) * Z z y) = sumU b (fun z => X x z * Z z y) + sumU b (fun z => Y x z * Z z y)
  rw [← sumU_add]
  exact sumU_congr fun z => right_distrib _ _ _

theorem umul_add_right (X Y Z : UOp b) (x y : UV b) :
    umul Z (fun s t => X s t + Y s t) x y = umul Z X x y + umul Z Y x y := by
  show sumU b (fun z => Z x z * (X z y + Y z y)) = sumU b (fun z => Z x z * X z y) + sumU b (fun z => Z x z * Y z y)
  rw [← sumU_add]
  exact sumU_congr fun z => left_distrib _ _ _

theorem ucomm_add_left (X Y Z : UOp b) (x y : UV b) :
    ucomm (fun s t => X s t + Y s t) Z x y = ucomm X Z x y + ucomm Y Z x y := by
  show umul _ Z x y + -umul Z _ x y = (umul X Z x y + -umul Z X x y) + (umul Y Z x y + -umul Z Y x y)
  rw [umul_add_left, umul_add_right, sub_add_sub_comm]

theorem ucomm_self (X : UOp b) (x y : UV b) : ucomm X X x y = 𝟘 := add_neg_cancel _

theorem ucomm_antisymm (X Y : UOp b) (x y : UV b) : ucomm Y X x y = -ucomm X Y x y :=
  (neg_sub_eq _ _).symm

theorem ucomm_congr {X X' Y Y' : UOp b} (hX : ∀ s t, X s t = X' s t) (hY : ∀ s t, Y s t = Y' s t)
    (x y : UV b) : ucomm X Y x y = ucomm X' Y' x y := by
  have e1 : X = X' := funext fun s => funext fun t => hX s t
  have e2 : Y = Y' := funext fun s => funext fun t => hY s t
  rw [e1, e2]

/-! ## Composition order of the two adjacent stars -/

theorem K0_eq_Lleft' (c : Child b) : (K0 : UOp b) = Lleft c :=
  funext fun x => funext fun y => K0_eq_Lleft c x y

/-- Step commutator of history `α : L_left → K₁`. -/
theorem compose_left_first (c : Child b) (x y : UV b) :
    ucomm (K1 c) (Lleft c) x y = ucomm (Lright c) (Lleft c) x y := by
  rw [ucomm_congr (K1_eq_add c) (fun _ _ => rfl), ucomm_add_left, ucomm_self, zero_add]

/-- Step commutator of history `β : L_right → K₁`. -/
theorem compose_right_first (c : Child b) (x y : UV b) :
    ucomm (K1 c) (Lright c) x y = ucomm (Lleft c) (Lright c) x y := by
  rw [ucomm_congr (K1_eq_add c) (fun _ _ => rfl), ucomm_add_left, ucomm_self, add_zero]

/-- **Opposite step commutators**: `[K₁, L_right] = −[K₁, L_left]`. -/
theorem compose_opposite (c : Child b) (x y : UV b) :
    ucomm (K1 c) (Lright c) x y = -ucomm (K1 c) (Lleft c) x y := by
  rw [compose_right_first, compose_left_first, ucomm_antisymm]

/-- `[K₁, L_left] = C₁₀`. -/
theorem compose_left_eq_C10 (c : Child b) (x y : UV b) : ucomm (K1 c) (Lleft c) x y = C10 c x y := by
  show ucomm (K1 c) (Lleft c) x y = ucomm (K1 c) K0 x y
  rw [K0_eq_Lleft' c]

/-- **Nonvanishing**: both composition orders have nonzero step commutators. -/
theorem compose_nonzero (c : Child b) :
    (∃ x y, ucomm (K1 c) (Lleft c) x y ≠ 𝟘) ∧ (∃ x y, ucomm (K1 c) (Lright c) x y ≠ 𝟘) := by
  obtain ⟨x, y, h⟩ := C10_nonzero c
  refine ⟨⟨x, y, by rw [compose_left_eq_C10]; exact h⟩, ⟨x, y, fun e => h ?_⟩⟩
  rw [compose_opposite, compose_left_eq_C10] at e
  exact neg_eq_zero' e

/-- **Different intermediate responses**: `L_left ≠ L_right` (entry at the center `v`). -/
theorem compose_intermediate_ne (c : Child b) : Lleft c UV.left UV.left ≠ Lright c UV.left UV.left := by
  rw [← K0_eq_Lleft c, K0_ll, (Lright_outside c UV.left (fun a => by cases a <;> exact fun e => nomatch e) UV.left).1]
  exact natCast_ne_zero_of_pos (child_pos c)

/-- **Same final network operator**: both orders end in `K₁ = L_left + L_right`. -/
theorem compose_same_final (c : Child b) (x y : UV b) : K1 c x y = Lleft c x y + Lright c x y :=
  K1_eq_add c x y

/-! ## Interface histories -/

theorem one_ne_neg_nonneg {x : QStar} (hx : 𝟘 ≤ x) : (𝟙 : QStar) ≠ -x := fun e => by
  have h : (𝟙 : QStar) + x = 𝟘 := by rw [e, neg_add_cancel]
  exact one_ne_zero' (eq_zero_of_add_eq_zero_nonneg zero_le_one hx h)

/-- **Different first skew data**: the interface-retaining history `K₀ → K₁ → K₂` starts with
`C₁₀`, the direct history `K₀ → K₂` with `C₂₀`, and `C₁₀ ≠ C₂₀` (entry `(c::c::v, v)`). -/
theorem interface_first_ne (c : Child b) : C10 c (UV.right c) UV.left ≠ C20 c (UV.right c) UV.left := by
  rw [C10_entry, C20_entry]
  exact one_ne_neg_nonneg (mul_nonneg (le_of_lt (inv_pos (natCast_pos (TreeN.zero_lt_succ b))))
    (natCast_nonneg b))

/-- Both interface histories end in the same response `K₂`, the DtN response of the actual
two-star tree with the shared vertex dropped. -/
theorem interface_same_final (v : Word (Child b)) (c : Child b) (x y : UV b) :
    FTree.dtnMat (FTree.twoStarTree v c) (FTree.dropB (c :: v)) (uembed v c x) (uembed v c y) = K2 c x y :=
  FTree.twoStar_shared_elim v c x y

/-- **`b = 1`: different aggregates.**  `Σ_C(K₀ → K₁ → K₂) = C₁₀ + [K₂, K₁] = C₁₀` (as
`C₁₂ = 0`) differs from `Σ_C(K₀ → K₂) = C₂₀`. -/
theorem interface_sigma_ne_one (c : Child TreeN.one) :
    C10 c (UV.right c) UV.left + ucomm (K2 c) (K1 c) (UV.right c) UV.left ≠ C20 c (UV.right c) UV.left := by
  have h0 : ucomm (K2 c) (K1 c) (UV.right c) UV.left = 𝟘 := by
    rw [ucomm_antisymm]
    show -C12 c (UV.right c) UV.left = 𝟘
    rw [C12_zero_one c, neg_zero]
  rw [h0, add_zero]
  exact interface_first_ne c

/-! ## Schur schedules on one local star -/

/-- All vertices are terminals. -/
def allT : LV b → Bool := fun _ => true

theorem dtnMat_allT (u w : LV b) : dtnMat allT u w = respR (fun _ => true) u w :=
  dtnMat_center_retained (B := allT) rfl u w

theorem dtnMat_cfg_true (A : Sel b) (u w : LV b) : dtnMat (cfg true A) u w = respR A u w :=
  dtnMat_center_retained (B := cfg true A) rfl u w

theorem dtnMat_cfg_false (A : Sel b) (u w : LV b) : dtnMat (cfg false A) u w = respP A u w :=
  dtnMat_center_eliminated (B := cfg false A) rfl u w

/-- Schedule `α`: eliminate the leaves outside `A`, then the center (stages latest first). -/
def scheduleα (A : Sel b) : List (LV b → Bool) := [cfg true A, allT]

/-- Schedule `β`: eliminate the center, then the leaves outside `A`. -/
def scheduleβ : List (LV b → Bool) := [cfg false (fun _ => true), allT]

/-- **Final agreement**: both schedules end at the same terminal set `A` (center eliminated), so
their final responses coincide: `P_A`. -/
theorem schedule_final (A : Sel b) (u w : LV b) : dtnMat (cfg false A) u w = respP A u w :=
  dtnMat_cfg_false A u w

/-- `Σ_C` of schedule `α` equals `[R_A, R_all]`. -/
theorem scheduleα_sigma (A : Sel b) (u w : LV b) :
    sigmaC dtnMat (cfg false A) (scheduleα A) u w = comm (respR A) (respR (fun _ => true)) u w := by
  show comm (dtnMat (cfg false A)) (dtnMat (cfg true A)) u w +
    (comm (dtnMat (cfg true A)) (dtnMat allT) u w + 𝟘) = _
  rw [comm_congr' (dtnMat_cfg_false A) (dtnMat_cfg_true A), comm_congr' (dtnMat_cfg_true A) dtnMat_allT,
    add_zero]
  have hz : comm (respP A) (respR A) u w = 𝟘 := by
    refine (commPR_zero_iff A A).mpr (fun h => ?_) u w
    obtain ⟨i, hi, hni⟩ := h.2
    rw [hi] at hni
    exact nomatch hni
  rw [hz, zero_add]

/-- `Σ_C` of schedule `β` vanishes. -/
theorem scheduleβ_sigma (A : Sel b) (u w : LV b) :
    sigmaC dtnMat (cfg false A) (scheduleβ (b := b)) u w = 𝟘 := by
  show comm (dtnMat (cfg false A)) (dtnMat (cfg false (fun _ => true))) u w +
    (comm (dtnMat (cfg false (fun _ => true))) (dtnMat allT) u w + 𝟘) = 𝟘
  rw [comm_congr' (dtnMat_cfg_false A) (dtnMat_cfg_false _),
    comm_congr' (dtnMat_cfg_false _) dtnMat_allT, add_zero]
  have h1 : comm (respP A) (respP (fun _ => true)) u w = 𝟘 :=
    (nested_PP_zero (A := A) (B := fun _ => true) (fun _ _ => rfl)) u w
  have h2 : comm (respP (fun _ => true)) (respR (fun _ => true)) u w = 𝟘 := by
    refine (commPR_zero_iff (fun _ => true) (fun _ => true)).mpr (fun h => ?_) u w
    obtain ⟨i, _, hni⟩ := h.2
    exact nomatch hni
  rw [h1, h2, add_zero]

/-- **Schedule dependence of the intermediate aggregate**: for `∅ ≠ A ≠ all`, the two schedules
with the same final response have different `Σ_C`. -/
theorem schedule_sigma_ne {A : Sel b} (hA : ∃ i, A i = true) (hA' : ∃ d, A d = false) :
    ∃ u w, sigmaC dtnMat (cfg false A) (scheduleα A) u w ≠ sigmaC dtnMat (cfg false A) (scheduleβ (b := b)) u w := by
  obtain ⟨i, hi⟩ := hA
  obtain ⟨d, hd⟩ := hA'
  have hne : A ≠ (fun _ => true) := fun e => by rw [e] at hd; exact nomatch hd
  obtain ⟨u, w, h⟩ := nested_respR_noncommute ⟨i, hi⟩ (B := fun _ => true) (fun _ _ => rfl) hne
  exact ⟨u, w, by rw [scheduleα_sigma, scheduleβ_sigma]; exact h⟩

/-- The intermediate responses of the two schedules differ (center entry `|A|` versus `0`). -/
theorem schedule_intermediate_ne {A : Sel b} (hA : ∃ i, A i = true) :
    dtnMat (cfg true A) LV.center LV.center ≠ dtnMat (cfg false (fun _ => true) : LV b → Bool) LV.center LV.center := by
  obtain ⟨i, hi⟩ := hA
  rw [dtnMat_cfg_true, dtnMat_cfg_false, respP_center_col]
  exact card_ne_zero hi

/-! ## Mandatory static control: attaching a harmonic subtree -/

namespace FTree

/-- **Attachment invariance of the DtN response.**  Let `T` be glued from `T₁` and an attached
block `T₂` meeting `T₁` exactly in the vertex `p`, let the terminal set `B` meet `T₁`, contain no
vertex of `T₂` (so `p` and all new vertices are harmonic interior vertices).  Then
`Λ_B(T) = Λ_B(T₁)` on the whole ambient carrier. -/
theorem attach_dtn_invariant {T T₁ T₂ : FTree b} (G : GlueData T T₁ T₂) {B : Word (Child b) → Bool}
    (hB : BNonempty T₁ B) {p : Word (Child b)} (hp₁ : InL p T₁.verts) (hp₂ : InL p T₂.verts)
    (hint : ∀ x, InL x T₁.verts → InL x T₂.verts → x = p) (hB₂ : ∀ x, InL x T₂.verts → B x = false)
    (x y : Word (Child b)) : dtnMat T B x y = dtnMat T₁ B x y := by
  have hBT : BNonempty T B := match hB with | ⟨g, hg, hgB⟩ => ⟨g, (block_sub G).1 g hg, hgB⟩
  have hl : ∀ z, InL z [p] ↔ (InL z T₁.verts ∧ InL z T₂.verts ∧ B z = false) := fun z =>
    ⟨fun h => by
      cases h with
      | inl e => rw [e]; exact ⟨hp₁, hp₂, hB₂ p hp₂⟩
      | inr h => exact h.elim,
     fun ⟨h1, h2, _⟩ => Or.inl (hint z h1 h2)⟩
  have hnd : NodupL [p] := ⟨fun h => h, trivial⟩
  have hS₂ : BNonempty T₂ (addL B [p]) := ⟨p, hp₂, by
    show (B p || memB p [p]) = true
    rw [memB_true (show InL p [p] from Or.inl rfl)]
    cases B p <;> rfl⟩
  have hterm : ∀ z, InL z T₂.verts → addL B [p] z = true → z = p := fun z hz h => by
    have h' : (B z || memB z [p]) = true := h
    rw [hB₂ z hz] at h'
    cases (memB_iff z [p]).mp h' with
    | inl e => exact e
    | inr e => exact e.elim
  have hzero : ∀ u w, dtnMat T₂ (addL B [p]) u w = 𝟘 := by
    intro u w
    cases in_cases T₂ (addL B [p]) u with
    | inr hu => exact dtnMat_row_zero T₂ hS₂ hu w
    | inl hu =>
      have hup : u = p := hterm u hu.1 hu.2
      cases in_cases T₂ (addL B [p]) w with
      | inr hw => exact dtnMat_col_zero T₂ hS₂ hw u
      | inl hw =>
        have hwp : w = p := hterm w hw.1 hw.2
        have hrow := dtnMat_row_sum T₂ hS₂ u
        have hfun : ∀ z, InL z T₂.verts → dtnMat T₂ (addL B [p]) u z = pt p z * dtnMat T₂ (addL B [p]) u z :=
          fun z hz => by
            cases decEq z p with
            | isTrue e => rw [e, pt_self, one_mul]
            | isFalse n =>
              rw [pt_ne n, zero_mul]
              refine dtnMat_col_zero T₂ hS₂ (fun hz' => ?_) u
              cases hb : addL B [p] z with
              | false => rfl
              | true => exact absurd (hterm z hz' hb) n
        rw [sumL_congr hfun, sumL_pt_mem T₂.nodup hp₂] at hrow
        rw [hwp]
        exact hrow
  rw [← glue_reduce G hBT ⟨p, hp₁, hp₂⟩ hnd hl x y,
    schurSeq_congr [p] (K' := dtnMat T₁ (addL B [p])) (fun u w => by rw [hzero u w, add_zero])]
  exact schurSeq_dtn T₁ [p] B hnd (fun v hv => by
    cases hv with
    | inl e => rw [e]; exact ⟨hp₁, hB₂ p hp₂⟩
    | inr h => exact h.elim) hB x y

end FTree

end LocalStar
end
