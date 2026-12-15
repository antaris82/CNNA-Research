import Phase3_0093.DynamicSchur
import Bridge.RealEvaluation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic
-- CL-75 (claim b76c9f7dfe8f453e8203d3852ec28d11): accepted candidate DynamicSchurBridge.lean, body verbatim; integrated as comparison module Bridge.DynamicSchur.DynamicSchurBridge.
-- No import line was renamed; all other lines are unchanged.

open Matrix

namespace CNNAComparison.DynamicSchurBridge

noncomputable section

variable {B I : Type} [Fintype B] [Fintype I] [DecidableEq I]

def liftBlock (P : Matrix B B ℝ) (Q : Matrix I B ℝ)
    (D : Matrix I I ℝ) (L : Matrix I B ℝ) : Matrix B B ℝ :=
    P + Qᴴ*L + Lᴴ*Q + Lᴴ*D*L

def schur (P : Matrix B B ℝ) (Q : Matrix I B ℝ) (D : Matrix I I ℝ) : Matrix B B ℝ :=
    P - Qᴴ*D⁻¹*Q

omit [Fintype B] in
theorem block_defect (P : Matrix B B ℝ) (Q : Matrix I B ℝ)
    (D : Matrix I I ℝ) (hD : D.PosDef) (L : Matrix I B ℝ) :
    liftBlock P Q D L - schur P Q D = (Q+D*L)ᴴ * D⁻¹ * (Q+D*L) := by
    have hu := isUnit_iff_ne_zero.mpr hD.det_pos.ne'
    have hLeft := Matrix.mul_nonsing_inv D hu
    have hRight := Matrix.nonsing_inv_mul D hu
    have hHerm : Dᴴ = D := hD.1
    unfold liftBlock schur
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hHerm,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
        ← Matrix.mul_assoc D⁻¹ D, hRight, Matrix.one_mul]
    rw [← Matrix.mul_assoc D D⁻¹, hLeft, Matrix.one_mul]
    abel

theorem defect_nonneg (P : Matrix B B ℝ) (Q : Matrix I B ℝ)
    (D : Matrix I I ℝ) (hD : D.PosDef) (L : Matrix I B ℝ) :
    (liftBlock P Q D L - schur P Q D).PosSemidef := by
    rw [block_defect P Q D hD L]
    exact hD.inv.posSemidef.conjTranspose_mul_mul_same _

theorem defect_kernel (P : Matrix B B ℝ) (Q : Matrix I B ℝ)
    (D : Matrix I I ℝ) (hD : D.PosDef) (L : Matrix I B ℝ) (x : B → ℝ) :
    (liftBlock P Q D L - schur P Q D) *ᵥ x = 0 ↔ (Q + D*L) *ᵥ x = 0 := by
    rw [block_defect P Q D hD L]
    let F := Q+D*L
    change (Fᴴ*D⁻¹*F) *ᵥ x = 0 ↔ F *ᵥ x = 0
    constructor
    · intro H
      by_contra h
      have hp := hD.inv.dotProduct_mulVec_pos h
      have hz := congrArg (fun y => star x ⬝ᵥ y) H
      change star x ⬝ᵥ ((Fᴴ*D⁻¹*F) *ᵥ x) = star x ⬝ᵥ (0 : B → ℝ) at hz
      simp only [dotProduct_zero, ← Matrix.mulVec_mulVec, star_mulVec,
        dotProduct_mulVec, Matrix.vecMul_vecMul] at hz hp
      linarith
    · intro H
      rw [← Matrix.mulVec_mulVec, H, Matrix.mulVec_zero]

omit [Fintype B] in
theorem dynamic_defect (P : Matrix B B ℝ) (MI KI : Matrix I I ℝ)
    (MB KB : Matrix I B ℝ) (τ : ℝ) (hMI : MI.PosDef) (hKI : KI.PosSemidef)
    (hτ : 0 ≤ τ) (L : Matrix I B ℝ) (hL : KB + KI*L = 0) :
    let D := MI + τ • KI
    let Q := MB + τ • KB
    liftBlock P Q D L - schur P Q D = (MB+MI*L)ᴴ * D⁻¹ * (MB+MI*L) := by
    dsimp only
    have hD : (MI + τ • KI).PosDef := by
      exact hMI.add_posSemidef (hKI.smul hτ)
    have hF : MB + τ • KB + (MI + τ • KI)*L = MB+MI*L := by
      rw [Matrix.add_mul, Matrix.smul_mul, add_add_add_comm, ← smul_add, hL, smul_zero, add_zero]
    rw [block_defect _ _ _ hD L, hF]

section Tangency

variable [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
theorem harmonic_lift (KI : Matrix I I ℝ) (KB : Matrix I B ℝ) (hKI : KI.PosDef) :
    KB + KI * (-(KI⁻¹ * KB)) = 0 := by
    have hu : IsUnit KI.det := isUnit_iff_ne_zero.mpr hKI.det_pos.ne'
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv KI hu, Matrix.one_mul]
    exact add_neg_cancel _

omit [DecidableEq I] in
theorem harmonic_tangency (U S : Matrix B B ℝ) (F L : Matrix I B ℝ)
    (hM : (U+Lᴴ*F).PosDef) :
    (∀ x : B → ℝ, ∃ a : B → ℝ, U *ᵥ a = -(S *ᵥ x) ∧ F *ᵥ a = 0) ↔
      F * (U+Lᴴ*F)⁻¹ * S = 0 := by
    let M := U+Lᴴ*F
    let R := M⁻¹*S
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
    have hsolve (x : B → ℝ) : M *ᵥ (-(R *ᵥ x)) = -(S *ᵥ x) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
      change -( (M*(M⁻¹*S)) *ᵥ x) = _
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hu, Matrix.one_mul]
    have hproj (a : B → ℝ) (ha : F *ᵥ a = 0) : M *ᵥ a = U *ᵥ a := by
      change (U+Lᴴ*F) *ᵥ a = U *ᵥ a
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero, add_zero]
    rw [Matrix.mul_assoc]
    change (∀ x : B → ℝ, ∃ a : B → ℝ, U *ᵥ a = -(S *ᵥ x) ∧ F *ᵥ a = 0) ↔ F*R = 0
    constructor
    · intro H
      apply Matrix.mulVec_injective
      funext x
      obtain ⟨a,ha,hf⟩ := H x
      have he : a = -(R *ᵥ x) := hM.mulVec_injective ((hproj a hf).trans (ha.trans (hsolve x).symm))
      rw [he, Matrix.mulVec_neg, neg_eq_zero] at hf
      rw [← Matrix.mulVec_mulVec, hf, Matrix.zero_mulVec]
    · intro H x
      have hf : F *ᵥ (-(R *ᵥ x)) = 0 := by
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, H, Matrix.zero_mulVec, neg_zero]
      exact ⟨_,(hproj _ hf).symm.trans (hsolve x),hf⟩

omit [DecidableEq B] in
theorem lift_mass_positive {J : Type} [Fintype J] (M : Matrix J J ℝ) (hM : M.PosDef)
    (E : Matrix J B ℝ) (hE : Function.Injective E.mulVec) : (Eᴴ*M*E).PosDef :=
    hM.conjTranspose_mul_mul_same hE

end Tangency

#print axioms harmonic_lift
#print axioms harmonic_tangency
#print axioms lift_mass_positive

section Witness

def elimOne {n : Type} (A : Matrix n n ℝ) (u : n → ℝ) (d : ℝ) : Matrix n n ℝ :=
    fun i j => A i j - u i * u j / d

private theorem inv_one_entry (d : ℝ) (hd : d ≠ 0) :
    (!![d] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = !![d⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i
    fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ hd

theorem scalar_schur {n : Type} (A : Matrix n n ℝ) (u : n → ℝ) (d : ℝ) (hd : d ≠ 0) :
    schur A (Matrix.of (fun (_ : Fin 1) j => u j)) (!![d] : Matrix (Fin 1) (Fin 1) ℝ) = elimOne A u d := by
    unfold schur elimOne
    rw [inv_one_entry d hd]
    ext i j
    rw [Matrix.sub_apply]
    congr 1
    rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
    change star (u i) * d⁻¹ * u j = _
    rw [star_trivial, div_eq_mul_inv]
    ring

private theorem eval_inv (a : QStar) (ha : rationalValue a ≠ 0) :
    rationalValue (TField.inv a) = (rationalValue a)⁻¹ := by
    have H := congrArg rationalValue (TField.mul_inv_cancel' (K := QStar)
        (a := a) (by intro h; exact ha (h ▸ rational_zero)))
    rw [rational_mul, rational_one] at H
    rw [← one_div]
    exact (eq_div_iff ha).mpr ((mul_comm _ _).trans H)

theorem scalar_native_pivot (k d r z : QStar) (hd : rationalValue d ≠ 0) :
    (rationalValue k + rationalValue r * rationalValue z +
      rationalValue r * rationalValue z + rationalValue d * rationalValue z^2)
      - (rationalValue k - rationalValue r^2/rationalValue d) =
      rationalValue d * (rationalValue z + rationalValue r/rationalValue d)^2 := by
    have H := congrArg rationalValue (LocalStar.cnnaDynamicPivotDefect k d r z
      (by intro h; exact hd (h ▸ rational_zero)))
    simp only [rational_add, rational_mul, rational_neg, eval_inv d hd] at H
    simp only [div_eq_mul_inv]
    linarith only [H]

def boundary (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1+z,0;0,1+z]

def postPendant (z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
    elimOne !![1+z,0,-1;0,1+z,-1;-1,-1,3+z] ![0,0,-1] (1+z)

def midpoint (z : ℝ) : ℝ := 2+z+z/(1+z)

theorem post_pendant_entries (z : ℝ) (hz : z ≠ -1) :
    postPendant z = !![1+z,0,-1;0,1+z,-1;-1,-1,midpoint z] := by
    have h1 : 1 + z ≠ 0 := by intro H; apply hz; linarith
    have h2 : (3:ℝ)+z-(1+z)⁻¹ = midpoint z := by
      unfold midpoint
      field_simp
      ring
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [postPendant, elimOne, h2]

def plain (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    elimOne (boundary z) ![-1,-1] (2+z)

def withPendant (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    elimOne (boundary z) ![-1,-1] (midpoint z)

def contrast (z : ℝ) : ℝ := 1/(2+z) - 1/midpoint z

theorem pendant_defect (z : ℝ) :
    withPendant z - plain z = fun _ _ => contrast z := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [withPendant, plain, elimOne, contrast]

theorem static_same : withPendant 0 = plain 0 := by
    apply sub_eq_zero.mp
    rw [pendant_defect]
    ext i j
    norm_num [contrast, midpoint]

theorem dynamic_visible {z : ℝ} (hz : 0 < z) : 0 < contrast z := by
    unfold contrast
    apply sub_pos.mpr
    apply one_div_lt_one_div_of_lt (by positivity)
    unfold midpoint
    have H : 0 < z/(1+z) := by positivity
    linarith

theorem plain_full_schur {z : ℝ} (hz : 0 ≤ z) :
    schur (boundary z) (!![-1,-1] : Matrix (Fin 1) (Fin 2) ℝ) (!![2+z]) = plain z := by
    have H := scalar_schur (boundary z) ![-1,-1] (2+z) (by positivity)
    exact H

theorem pendant_full_schur {z : ℝ} (hz : 0 ≤ z) :
    schur (boundary z) (!![-1,-1;0,0] : Matrix (Fin 2) (Fin 2) ℝ)
      (!![3+z,-1;-1,1+z]) = withPendant z := by
    let δ : ℝ := (3+z)*(1+z)-1
    have hδ : δ ≠ 0 := by
      have hh : 0 < (2:ℝ)+4*z+z^2 := by positivity
      have he : δ = 2+4*z+z^2 := by unfold δ; ring
      rw [he]
      exact hh.ne'
    have h1 : 1+z ≠ 0 := by positivity
    have hmid : midpoint z ≠ 0 := by unfold midpoint; positivity
    have hi : (!![3+z,-1;-1,1+z] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        !![(1+z)/δ,1/δ;1/δ,(3+z)/δ] := by
      apply Matrix.inv_eq_right_inv
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
        field_simp [hδ] <;> unfold δ <;> ring
    unfold schur withPendant elimOne
    rw [hi]
    have hc : (1+z)/δ = 1/midpoint z := by
      apply (div_eq_div_iff hδ hmid).2
      rw [one_mul]
      unfold δ midpoint
      field_simp [h1]
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hc]

#print axioms plain_full_schur
#print axioms pendant_full_schur

theorem scalar_native_star (m s b : QStar) :
    (rationalValue m - rationalValue s * rationalValue b) *
      (rationalValue m + rationalValue s * rationalValue b) +
      (rationalValue s * rationalValue b)^2 = (rationalValue m)^2 := by
    have H := congrArg rationalValue (LocalStar.cnnaStarDynamicDefectNumerator m s b)
    simp only [rational_add, rational_mul, rational_neg] at H
    linarith only [H]

#print axioms scalar_native_star

end Witness

#print axioms scalar_schur
#print axioms scalar_native_pivot
#print axioms post_pendant_entries
#print axioms pendant_defect
#print axioms static_same
#print axioms dynamic_visible

omit [DecidableEq I] in
theorem harmonic_block_tangency [DecidableEq B]
    (MBB KBB : Matrix B B ℝ) (MB KB L : Matrix I B ℝ)
    (MI KI : Matrix I I ℝ) (hL : KB + KI*L = 0)
    (hM : (liftBlock MBB MB MI L).PosDef) :
    let S := liftBlock KBB KB KI L
    let F := MB + MI*L
    (∀ x : B → ℝ, ∃ a : B → ℝ,
      (MBB+MBᴴ*L) *ᵥ a = -((KBB+KBᴴ*L) *ᵥ x) ∧
        F *ᵥ a = -((KB+KI*L) *ᵥ x)) ↔
      F * (liftBlock MBB MB MI L)⁻¹ * S = 0 := by
    dsimp only
    have hMass : liftBlock MBB MB MI L = MBB+MBᴴ*L + Lᴴ*(MB+MI*L) := by
      unfold liftBlock
      rw [Matrix.mul_add, ← Matrix.mul_assoc, add_assoc]
    have hStiff : liftBlock KBB KB KI L = KBB+KBᴴ*L := by
      unfold liftBlock
      rw [add_assoc, Matrix.mul_assoc Lᴴ KI, ← Matrix.mul_add, hL, Matrix.mul_zero, add_zero]
    simp only [hStiff, hMass, hL, Matrix.zero_mulVec, neg_zero]
    exact harmonic_tangency _ _ _ _ (hMass ▸ hM)

theorem pendant_channels (z : ℝ) :
    (withPendant z - plain z) *ᵥ (![1,1] : Fin 2 → ℝ) =
      ![2*contrast z,2*contrast z] ∧
    (withPendant z - plain z) *ᵥ (![1,-1] : Fin 2 → ℝ) = 0 := by
    rw [pendant_defect]
    constructor <;> funext i <;> fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

#print axioms harmonic_block_tangency
#print axioms pendant_channels

#print axioms block_defect
#print axioms defect_nonneg
#print axioms defect_kernel
#print axioms dynamic_defect

end

end CNNAComparison.DynamicSchurBridge
