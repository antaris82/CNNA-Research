import Bridge.AveragedChannel.Projection
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Basic
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Edge.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Edge.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped BigOperators ENNReal InnerProductSpace
namespace CNNA.CL89
section Edge

variable {E : Type*} [DecidableEq E] {q : ℕ}

noncomputable abbrev H (E : Type*) := lp (fun _ : E => ℂ) 2

noncomputable def ket (e : E) : H E := lp.single 2 e 1

theorem inner_ket (e : E) (x : H E) : ⟪ket e, x⟫_ℂ = x e := by
  rw [ket, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

theorem norm_ket (e : E) : ‖ket e‖ = 1 := by
  rw [ket, lp.norm_single, norm_one]
  norm_num

noncomputable def ketLine (e : E) : ℂ →ₗᵢ[ℂ] H E :=
  LinearIsometry.toSpanSingleton ℂ (H E) (norm_ket e)

theorem ketLine_apply (e : E) (t : ℂ) : ketLine e t = t • ket e := rfl

theorem orthogonal_child_ket (F : Fin q × E ≃ E) (i : Fin q) :
    OrthogonalFamily ℂ (fun _ : E => ℂ) (fun e => ketLine (F (i,e))) := by
  intro e f hef x y
  have hn : F (i,e) ≠ F (i,f) := fun h => hef (congrArg Prod.snd (F.injective h))
  rw [ketLine_apply, ketLine_apply, inner_smul_left, inner_smul_right,
    inner_ket, ket, lp.single_apply, Pi.single_eq_of_ne hn, mul_zero, mul_zero]

noncomputable def child (F : Fin q × E ≃ E) (i : Fin q) : H E →L[ℂ] H E :=
  (orthogonal_child_ket F i).linearIsometry.toContinuousLinearMap

theorem child_ket (F : Fin q × E ≃ E) (i : Fin q) (e : E) :
    child F i (ket e) = ket (F (i,e)) := by
  unfold child ket
  rw [LinearIsometry.coe_toContinuousLinearMap, OrthogonalFamily.linearIsometry_apply_single,
    ketLine_apply, one_smul]
  rfl

theorem back_coord (F : Fin q × E ≃ E) (i : Fin q) (x : H E) (e : E) :
    (star (child F i) x) e = x (F (i,e)) := by
  rw [← inner_ket e, ← inner_ket (F (i,e)), ← child_ket F i e]
  exact ContinuousLinearMap.adjoint_inner_right (child F i) (ket e) x

theorem child_coord (F : Fin q × E ≃ E) (i j : Fin q) (x : H E) (e : E) :
    (child F i x) (F (j,e)) = if i = j then x e else 0 := by
  have h := (orthogonal_child_ket F i).hasSum_linearIsometry x
  have h' := (lp.evalCLM ℂ (fun _ : E => ℂ) 2 (F (j,e))).hasSum h
  have he (f : E) : (ketLine (F (i,f)) (x f)) (F (j,e)) =
      if i = j ∧ f = e then x f else 0 := by
    rw [ketLine_apply, lp.coeFn_smul, Pi.smul_apply, ket, lp.single_apply]
    by_cases hij : i = j
    · subst j
      by_cases hfe : f = e
      · subst f
        rw [Pi.single_eq_same, smul_eq_mul, mul_one]
        simp only [and_self, ite_true]
      · have hn : F (i,e) ≠ F (i,f) := fun h => hfe (congrArg Prod.snd (F.injective h)).symm
        rw [Pi.single_eq_of_ne hn, smul_zero]
        simp only [hfe, and_false, ite_false]
    · have hn : F (j,e) ≠ F (i,f) := fun h => hij (congrArg Prod.fst (F.injective h)).symm
      rw [Pi.single_eq_of_ne hn, smul_zero]
      simp only [hij, false_and, ite_false]
  change HasSum (fun f => (ketLine (F (i,f)) (x f)) (F (j,e))) ((child F i x) (F (j,e))) at h'
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hh := hasSum_ite_eq e (x e)
    refine h'.unique (hh.congr_fun ?_)
    intro f
    rw [he]
    by_cases h : f = e
    · subst f
      simp only [and_self, ite_true]
    · simp only [h, and_false, ite_false]
  · have hh : HasSum (fun _ : E => (0 : ℂ)) 0 := hasSum_zero
    rw [ite_eq_right hij]
    exact h'.unique (hh.congr_fun (fun f => by rw [he]; simp only [hij, false_and, ite_false]))

theorem child_relations (F : Fin q × E ≃ E) : ChildRelations (child F) := by
  intro i j
  ext x e
  change (star (child F i) (child F j x)) e = _
  rw [back_coord, child_coord]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, one_apply_eq_self]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), zero_apply, lp.coeFn_zero, Pi.zero_apply]

theorem child_complete (F : Fin q × E ≃ E) : CompleteChild (child F) := by
  unfold CompleteChild
  ext x y
  obtain ⟨⟨j,e⟩, rfl⟩ := F.surjective y
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, one_apply_eq_self]
  have h (i : Fin q) : (child F i (star (child F i) x)) (F (j,e)) =
      if i = j then x (F (j,e)) else 0 := by
    rw [child_coord]
    split_ifs with hi
    · subst i
      exact back_coord F j x e
    · rfl
  change (∑ i, (child F i (star (child F i) x)) (F (j,e))) = _
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

scoped instance realStarOperators : StarModule ℝ (H E →L[ℂ] H E) where
  star_smul r X := by
    change star ((r : ℂ) • X) = ((r : ℂ) • star X)
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]

theorem star_barycenter_coord (F : Fin q × E ≃ E) (x : H E) (e : E) :
    (star (barycenter (child F)) x) e = (q : ℝ)⁻¹ • ∑ i, x (F (i,e)) := by
  rw [barycenter, star_smul, star_trivial]
  rw [show star (∑ i, child F i) = ∑ i, star (child F i) from map_sum ContinuousLinearMap.adjoint _ _]
  simp only [smul_apply,
    lp.coeFn_smul, Pi.smul_apply, sum_apply, lp.coeFn_sum, Finset.sum_apply,
    back_coord]

variable [Nonempty E]
scoped instance nontrivialH : Nontrivial (H E) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  have h : ket e ≠ 0 := by
    intro he
    have hh := norm_ket e
    rw [he, norm_zero] at hh
    norm_num at hh
  exact ⟨⟨ket e, 0, h⟩⟩

theorem harmonic_fixed_iff_eigen (F : Fin q × E ≃ E) (hq : 2 ≤ q) (x : H E) :
    harmonic (child F) x = x ↔ star (barycenter (child F)) x = (q : ℝ)⁻¹ • x := by
  let S := child F
  have hS := child_relations F
  change harmonic S x = x ↔ star (barycenter S) x = (q : ℝ)⁻¹ • x
  constructor
  · intro hx
    have hh := DFunLike.congr_fun (star_barycenter_harmonic S hq hS) x
    change star (barycenter S) (harmonic S x) = (q : ℝ)⁻¹ • harmonic S x at hh
    rwa [hx] at hh
  · intro hx
    have hq₀ : (q : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by omega)
    have hD : defect S x = (1 - barycenter S) x := by
      change x - (q : ℝ) • (barycenter S (star (barycenter S) x)) =
        x - barycenter S x
      rw [hx, ContinuousLinearMap.map_smul_of_tower, smul_smul, mul_inv_cancel₀ hq₀, one_smul]
    have hu := isUnit_one_sub_of_norm_lt_one (barycenter_norm_lt_one S hq hS)
    have hJ : lift S x = x := by
      have hh := DFunLike.congr_fun (Ring.inverse_mul_cancel (1 - barycenter S) hu) x
      change Ring.inverse (1 - barycenter S) ((1 - barycenter S) x) = x at hh
      change Ring.inverse (1 - barycenter S) (defect S x) = x
      rwa [hD]
    have hh := DFunLike.congr_fun (harmonic_lift S hq hS) x
    change harmonic S (lift S x) = lift S x at hh
    rwa [hJ] at hh

def Flow (F : Fin q × E ≃ E) (x : H E) : Prop :=
  ∀ e, x e = ∑ i, x (F (i,e))

theorem harmonic_fixed_iff_flow (F : Fin q × E ≃ E) (hq : 2 ≤ q) (x : H E) :
    harmonic (child F) x = x ↔ Flow F x := by
  rw [harmonic_fixed_iff_eigen F hq]
  have hq₀ : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro h e
    have hh := congrArg (fun y : H E => y e) h
    change (star (barycenter (child F)) x) e = (q : ℝ)⁻¹ • x e at hh
    rw [star_barycenter_coord F] at hh
    exact (smul_right_injective ℂ (inv_ne_zero hq₀) hh).symm
  · intro h
    apply Subtype.ext
    funext e
    change (star (barycenter (child F)) x) e = (q : ℝ)⁻¹ • x e
    rw [star_barycenter_coord F, ← h e]

theorem harmonic_orthogonal_projector (F : Fin q × E ≃ E) (hq : 2 ≤ q) :
    star (harmonic (child F)) = harmonic (child F) ∧
      harmonic (child F) * harmonic (child F) = harmonic (child F) ∧
      ∀ x, harmonic (child F) x = x ↔ Flow F x :=
  ⟨harmonic_star _, harmonic_idem _ hq (child_relations F), harmonic_fixed_iff_flow F hq⟩

end Edge
end CNNA.CL89
