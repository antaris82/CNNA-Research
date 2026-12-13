module

public import LocalStar.ResponseP

@[expose] public section

/-!
# B6–B7. Harmonic extension and the local Dirichlet-to-Neumann response

A **terminal (boundary) set** is a Boolean selection `B : LV b → Bool` of local vertices; its
complement is the interior.  Only nonempty boundaries (`∃ x, B x = true`) are used for the
harmonic theory.

* `IsHarmonicExt B f U` — `U = f` on `B` and the Kirchhoff equations `L(U)_x = 0` at every
  interior vertex;
* `harmExt B f` — the explicit extension: interior vertices receive the center value, which is
  `f_r` if the center is retained and the retained mean `μ_A f` otherwise;
* existence (`harmExt_spec`), uniqueness (`harmExt_unique`), and the energy-minimizing property
  (`harmExt_energy_min`);
* `dtn B f` — the DtN response on `B`, zero-extended to the labelled carrier; `dtnMat B` its
  matrix (response to unit vectors);
* **normal forms** (`dtnMat_center_retained`, `dtnMat_center_eliminated`):
  `dtnMat B = R_A` if the center is retained and `dtnMat B = P_A` otherwise, where
  `A = leafSel B` is the set of retained children.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-- The retained children of a boundary set. -/
def leafSel (B : LV b → Bool) : Child b → Bool := fun i => B (LV.leaf i)

/-- Nonempty boundary. -/
def BNonempty (B : LV b → Bool) : Prop := ∃ x, B x = true

/-- `U` is a harmonic extension of the boundary data `f`. -/
def IsHarmonicExt (B : LV b → Bool) (f U : LV b → QStar) : Prop :=
  (∀ x, B x = true → U x = f x) ∧ (∀ x, B x = false → lap U x = 𝟘)

/-- The value assigned to the center (and to every interior leaf). -/
def centerVal (B : LV b → Bool) (f : LV b → QStar) : QStar :=
  match B LV.center with
  | true => f LV.center
  | false => meanA (leafSel B) f

/-- The explicit harmonic extension. -/
def harmExt (B : LV b → Bool) (f : LV b → QStar) : LV b → QStar := fun x =>
  match B x with
  | true => f x
  | false => centerVal B f

theorem harmExt_bdry {B : LV b → Bool} {x : LV b} (f : LV b → QStar) (h : B x = true) :
    harmExt B f x = f x := by
  unfold harmExt
  rw [h]

theorem harmExt_int {B : LV b → Bool} {x : LV b} (f : LV b → QStar) (h : B x = false) :
    harmExt B f x = centerVal B f := by
  unfold harmExt
  rw [h]

theorem harmExt_center (B : LV b → Bool) (f : LV b → QStar) :
    harmExt B f LV.center = centerVal B f := by
  cases h : B LV.center with
  | false => exact harmExt_int f h
  | true =>
    rw [harmExt_bdry f h]
    unfold centerVal
    rw [h]

theorem centerVal_retained {B : LV b → Bool} (f : LV b → QStar) (h : B LV.center = true) :
    centerVal B f = f LV.center := by
  unfold centerVal
  rw [h]

theorem centerVal_eliminated {B : LV b → Bool} (f : LV b → QStar) (h : B LV.center = false) :
    centerVal B f = meanA (leafSel B) f := by
  unfold centerVal
  rw [h]

theorem volt_harmExt (B : LV b → Bool) (f : LV b → QStar) (i : Child b) :
    volt (harmExt B f) i = ind (leafSel B i) * (f (LV.leaf i) + -centerVal B f) := by
  unfold volt
  rw [harmExt_center]
  show _ = ind (B (LV.leaf i)) * _
  cases h : B (LV.leaf i) with
  | false => rw [harmExt_int f h, add_neg_cancel, ind_false, zero_mul]
  | true => rw [harmExt_bdry f h, ind_true, one_mul]

theorem leafSel_nonempty {B : LV b → Bool} (hB : BNonempty B) (hc : B LV.center = false) :
    ∃ i, leafSel B i = true := by
  obtain ⟨x, hx⟩ := hB
  cases x with
  | center => rw [hc] at hx; exact nomatch hx
  | leaf i => exact ⟨i, hx⟩

/-- **Existence** of the harmonic extension for every nonempty boundary. -/
theorem harmExt_spec {B : LV b → Bool} (hB : BNonempty B) (f : LV b → QStar) :
    IsHarmonicExt B f (harmExt B f) := by
  refine ⟨fun x hx => harmExt_bdry f hx, fun x hx => ?_⟩
  cases x with
  | leaf i =>
    rw [lap_leaf, volt_harmExt]
    show ind (B (LV.leaf i)) * _ = 𝟘
    rw [hx, ind_false, zero_mul]
  | center =>
    rw [lap_center, sumC_congr (volt_harmExt B f), centerVal_eliminated f hx,
      sum_dev_zero (leafSel B) (leafSel_nonempty hB hx) f, neg_zero]

/-- The Kirchhoff equations force interior leaves to the center value, and the voltage of every
star edge is the retained indicator times `f_i − U_r`. -/
theorem volt_of_harmonic {B : LV b → Bool} {f U : LV b → QStar} (hU : IsHarmonicExt B f U)
    (i : Child b) : volt U i = ind (leafSel B i) * (f (LV.leaf i) + -U LV.center) := by
  show _ = ind (B (LV.leaf i)) * _
  cases h : B (LV.leaf i) with
  | false =>
    have h2 := hU.2 (LV.leaf i) h
    rw [lap_leaf] at h2
    rw [h2, ind_false, zero_mul]
  | true =>
    unfold volt
    rw [hU.1 (LV.leaf i) h, ind_true, one_mul]

/-- **Uniqueness** of the harmonic extension. -/
theorem harmExt_unique {B : LV b → Bool} (hB : BNonempty B) {f U : LV b → QStar}
    (hU : IsHarmonicExt B f U) : U = harmExt B f := by
  have hc : U LV.center = centerVal B f := by
    cases h : B LV.center with
    | true => rw [centerVal_retained f h, hU.1 LV.center h]
    | false =>
      rw [centerVal_eliminated f h]
      obtain ⟨i0, hi0⟩ := leafSel_nonempty hB h
      have hk := card_ne_zero (K := QStar) hi0
      have h2 := hU.2 LV.center h
      rw [lap_center, sumC_congr (volt_of_harmonic hU)] at h2
      have h3 : sumC b (fun i => ind (leafSel B i) * (f (LV.leaf i) + -U LV.center)) = 𝟘 := by
        rw [← neg_neg (sumC b _), h2, neg_zero]
      rw [sumC_congr (fun i => mul_sub (ind (leafSel B i)) (f (LV.leaf i)) (U LV.center)),
        sumC_sub, sumC_mul_right, ← card_eq_sum (K := QStar) b (leafSel B)] at h3
      have h4 := (sub_eq_zero_iff _ _).mp h3
      exact eq_inv_mul_of_mul_eq hk h4.symm
  funext x
  cases h : B x with
  | true => rw [harmExt_bdry f h, hU.1 x h]
  | false =>
    rw [harmExt_int f h]
    cases x with
    | center => exact hc
    | leaf i =>
      have h2 := hU.2 (LV.leaf i) h
      rw [lap_leaf] at h2
      rw [(sub_eq_zero_iff _ _).mp h2, hc]

/-- If the boundary is everything (empty interior), the extension is the data itself. -/
theorem harmExt_full {B : LV b → Bool} (hB : ∀ x, B x = true) (f : LV b → QStar) :
    harmExt B f = f := funext fun x => harmExt_bdry f (hB x)

/-- **Energy minimization**: among all potentials agreeing with `f` on `B`, the harmonic
extension has the least energy. -/
theorem harmExt_energy_min {B : LV b → Bool} (hB : BNonempty B) (f U : LV b → QStar)
    (hUB : ∀ x, B x = true → U x = f x) : energy (harmExt B f) ≤ energy U := by
  have hH := harmExt_spec hB f
  have hU : U = fun x => harmExt B f x + (U x + -harmExt B f x) := funext fun x => by
    rw [add_comm (U x), ← add_assoc, add_neg_cancel, zero_add]
  have hcross : ebil (harmExt B f) (fun x => U x + -harmExt B f x) = 𝟘 := by
    rw [ebil_comm, ← pair_lap]
    apply sumV_eq_zero
    intro x
    cases h : B x with
    | true =>
      show (U x + -harmExt B f x) * lap (harmExt B f) x = 𝟘
      rw [hUB x h, harmExt_bdry f h, add_neg_cancel, zero_mul]
    | false =>
      show (U x + -harmExt B f x) * lap (harmExt B f) x = 𝟘
      rw [hH.2 x h, mul_zero]
  rw [hU, energy_add, hcross, mul_zero, add_zero]
  have h2 := add_le_add_left (energy (harmExt B f)) (energy_nonneg (fun x => U x + -harmExt B f x))
  rw [add_zero] at h2
  exact h2

/-! ## The DtN response -/

/-- The DtN response on `B`, zero-extended to the labelled carrier. -/
def dtn (B : LV b → Bool) (f : LV b → QStar) : LV b → QStar := fun x =>
  match B x with
  | true => lap (harmExt B f) x
  | false => 𝟘

/-- The zero-extended DtN matrix: response to unit vectors. -/
def dtnMat (B : LV b → Bool) : Op b := fun u w => dtn B (dV w) u

/-- The normal-form operator selected by the boundary type. -/
def nf (B : LV b → Bool) : Op b :=
  match B LV.center with
  | true => respR (leafSel B)
  | false => respP (leafSel B)

theorem nf_retained {B : LV b → Bool} (h : B LV.center = true) : nf B = respR (leafSel B) := by
  unfold nf
  rw [h]

theorem nf_eliminated {B : LV b → Bool} (h : B LV.center = false) : nf B = respP (leafSel B) := by
  unfold nf
  rw [h]

theorem dtn_bdry {B : LV b → Bool} {x : LV b} (f : LV b → QStar) (h : B x = true) :
    dtn B f x = lap (harmExt B f) x := by
  unfold dtn
  rw [h]

theorem dtn_int {B : LV b → Bool} {x : LV b} (f : LV b → QStar) (h : B x = false) :
    dtn B f x = 𝟘 := by
  unfold dtn
  rw [h]

/-- The DtN response acts by the normal-form operator. -/
theorem dtn_eq_act_nf (B : LV b → Bool) (f : LV b → QStar) (u : LV b) :
    dtn B f u = act (nf B) f u := by
  cases hc : B LV.center with
  | true =>
    rw [nf_retained hc]
    cases u with
    | center =>
      rw [dtn_bdry f hc, lap_center, sumC_congr (volt_harmExt B f), centerVal_retained f hc,
        act_respR_center]
    | leaf i =>
      rw [act_respR_leaf]
      cases h : B (LV.leaf i) with
      | true =>
        rw [dtn_bdry f h, lap_leaf, volt_harmExt, centerVal_retained f hc]
      | false =>
        rw [dtn_int f h]
        show 𝟘 = ind (B (LV.leaf i)) * _
        rw [h, ind_false, zero_mul]
  | false =>
    rw [nf_eliminated hc]
    cases u with
    | center => rw [dtn_int f hc, act_respP_center]
    | leaf i =>
      rw [act_respP_leaf]
      cases h : B (LV.leaf i) with
      | true =>
        rw [dtn_bdry f h, lap_leaf, volt_harmExt, centerVal_eliminated f hc]
      | false =>
        rw [dtn_int f h]
        show 𝟘 = ind (B (LV.leaf i)) * _
        rw [h, ind_false, zero_mul]

theorem act_dV (X : Op b) (w u : LV b) : act X (dV w) u = X u w := by
  unfold act
  rw [sumV_congr (fun x => mul_comm (X u x) (dV w x))]
  exact sumV_dV w (fun x => X u x)

theorem dtnMat_eq_nf (B : LV b → Bool) (u w : LV b) : dtnMat B u w = nf B u w := by
  unfold dtnMat
  rw [dtn_eq_act_nf, act_dV]

/-- The DtN response is linear: it acts by its own matrix. -/
theorem dtn_eq_act_dtnMat (B : LV b → Bool) (f : LV b → QStar) (u : LV b) :
    dtn B f u = act (dtnMat B) f u := by
  rw [dtn_eq_act_nf]
  exact sumV_congr fun w => by rw [dtnMat_eq_nf]

/-- **Normal form, center retained**: `Λ_B = R_A = Σ_{i∈A} (e_i − e_r)(e_i − e_r)ᵀ`. -/
theorem dtnMat_center_retained {B : LV b → Bool} (h : B LV.center = true) (u w : LV b) :
    dtnMat B u w = respR (leafSel B) u w := by
  rw [dtnMat_eq_nf, nf_retained h]

/-- **Normal form, center eliminated**: `Λ_B = P_A = I_A − (1/k) J_A`. -/
theorem dtnMat_center_eliminated {B : LV b → Bool} (h : B LV.center = false) (u w : LV b) :
    dtnMat B u w = respP (leafSel B) u w := by
  rw [dtnMat_eq_nf, nf_eliminated h]

/-- **Boundary energy = minimal energy**: `⟨f, Λ_B f⟩ = E(harmExt B f)`. -/
theorem dtn_boundary_energy {B : LV b → Bool} (hB : BNonempty B) (f : LV b → QStar) :
    pair f (dtn B f) = energy (harmExt B f) := by
  have hH := harmExt_spec hB f
  rw [← pair_lap_self]
  refine sumV_congr fun x => ?_
  cases h : B x with
  | true => rw [dtn_bdry f h, harmExt_bdry f h]
  | false => rw [dtn_int f h, hH.2 x h, mul_zero, mul_zero]

end LocalStar
end
