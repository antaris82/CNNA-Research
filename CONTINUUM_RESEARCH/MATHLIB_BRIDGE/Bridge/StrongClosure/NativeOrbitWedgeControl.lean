import Bridge.StrongClosure.ResponseWedgeGrowth
import Bridge.StrongClosure.PrimitiveOrbitDense
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate NativeOrbitWedgeControl.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.NativeOrbitWedgeControl.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless NormedSpace
open scoped InnerProductSpace

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "e" => fun o => p3daBinaryMode o []

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
variable {o : N} (ρ : CompatibleWords E o)

omit [CompleteSpace E] [Nontrivial E] in
theorem unit_eq_of_inner_one {u v : E} (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1)
    (h : inner ℝ u v = 1) : u = v := by
    have hu' := (real_inner_self_eq_norm_sq u).symm.trans hu
    have hv' := (real_inner_self_eq_norm_sq v).symm.trans hv
    have hn : ‖u - v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu', hv', h]
        norm_num
    have hz : ‖u - v‖ = 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)

omit [Nontrivial E] in
theorem native_seed_cut_wedge_control (hd : DenseRange ρ.embed) (a : OmegaHaarAnchorIndex) :
    ExpControlled (primitiveControlClosure ρ)
        (planeWedge (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o)))) := by
    let u := ρ.embed (e o)
    let w := ρ.generator a u
    have hu : inner ℝ u u = 1 := ρ.seed_unit
    have hw : inner ℝ w w = 1 := ((ρ.generator a).inner_map_map u u).trans hu
    obtain h | h | ⟨_,_,hl,hh⟩ := ρ.native_seed_overlap_cases a
    · have h' : u = w := unit_eq_of_inner_one hu hw h
      change ExpControlled _ (planeWedge u w)
      rw [← h', wedge_self]
      intro t
      rw [smul_zero, exp_zero]
      exact (primitiveControlClosure ρ).one_mem
    · have hv' : inner ℝ (-w) (-w) = 1 := by rw [inner_neg_left, inner_neg_right, neg_neg, hw]
      have h' : inner ℝ u (-w) = 1 := by
          change inner ℝ u w = -1 at h
          rw [inner_neg_right, h, neg_neg]
      have he := unit_eq_of_inner_one hu hv' h'
      have hn : w = (-1 : ℝ) • u := by rw [neg_one_smul, he, neg_neg]
      change ExpControlled _ (planeWedge u w)
      rw [hn, planeWedge_smul_right, wedge_self, smul_zero]
      intro t
      rw [smul_zero, exp_zero]
      exact (primitiveControlClosure ρ).one_mem
    · obtain ⟨v, _, _, ⟨t, hform⟩, hC⟩ := native_cut_exponential_control ρ hd a hl hh
      rw [hform, wedge_add_right, planeWedge_smul_right, planeWedge_smul_right,
          wedge_self, smul_zero, zero_add]
      exact expControlled_smul hC _

omit [CompleteSpace E] [Nontrivial E] in
theorem word_operator_mem_control (w : List OmegaHaarAnchorIndex) :
    (ρ.wordEquiv w).toLinearIsometry.toContinuousLinearMap ∈ primitiveControlClosure ρ :=
    subset_closure ⟨w,rfl⟩

omit [Nontrivial E] in
theorem native_word_neighbor_wedge (hd : DenseRange ρ.embed)
    (w : List OmegaHaarAnchorIndex) (a : OmegaHaarAnchorIndex) :
    ExpControlled (primitiveControlClosure ρ)
        (planeWedge (ρ.wordEquiv w (ρ.embed (e o))) (ρ.wordEquiv (a :: w) (ρ.embed (e o)))) := by
    let M := primitiveControlClosure ρ
    let U := ρ.wordEquiv w
    let A : E →L[ℝ] E := U.toLinearIsometry.toContinuousLinearMap
    let B : E →L[ℝ] E := U.symm.toLinearIsometry.toContinuousLinearMap
    have hA : A ∈ M := word_operator_mem_control ρ w
    obtain ⟨v, he⟩ := word_symm_is_word ρ hd w
    have hB : B ∈ M := by
        have h₀ : (ρ.wordEquiv v).toLinearIsometry.toContinuousLinearMap = B := by
            ext x
            exact congrArg (fun P : Equiv.Perm E => P x) he
        rw [← h₀]
        exact word_operator_mem_control ρ v
    have hAB : A * B = 1 := by
        ext x
        exact U.apply_symm_apply x
    have hun : A ∈ unitary (E →L[ℝ] E) :=
        (Unitary.linearIsometryEquiv.symm U).property
    have hconj := wedge_conjugation_semiconj A hun (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o)))
    exact conjugate_expControlled M A B _ _ hA hB hAB hconj (native_seed_cut_wedge_control ρ hd a)

omit [CompleteSpace E] [Nontrivial E] in
theorem word_seed_unit (w : List OmegaHaarAnchorIndex) :
    inner ℝ (ρ.wordEquiv w (ρ.embed (e o))) (ρ.wordEquiv w (ρ.embed (e o))) = 1 :=
    ((ρ.wordEquiv w).inner_map_map _ _).trans ρ.seed_unit

omit [CompleteSpace E] [Nontrivial E] in
theorem control_root_span :
    SubspaceWedges (primitiveControlClosure ρ) (ℝ ∙ ρ.embed (e o)) := by
    intro x hx y hy
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [wedge_smul_left, planeWedge_smul_right, wedge_self, smul_zero, smul_zero]
    intro t
    rw [smul_zero, exp_zero]
    exact (primitiveControlClosure ρ).one_mem

theorem adjoin_native_orbit_word (hd : DenseRange ρ.embed) (w : List OmegaHaarAnchorIndex) :
    ∀ S : Submodule ℝ E, FiniteDimensional ℝ S → ρ.embed (e o) ∈ S →
        SubspaceWedges (primitiveControlClosure ρ) S →
        ∃ T : Submodule ℝ E, S ≤ T ∧ FiniteDimensional ℝ T ∧
            SubspaceWedges (primitiveControlClosure ρ) T ∧ ρ.wordEquiv w (ρ.embed (e o)) ∈ T := by
    induction w with
    | nil =>
        intro S hS he hC
        exact ⟨S,le_rfl,hS,hC,he⟩
    | cons a w ih =>
        intro S hS he hC
        obtain ⟨T,hST,hT,hCT,hw⟩ := ih S hS he hC
        let : FiniteDimensional ℝ T := hT
        let b := ρ.wordEquiv (a :: w) (ρ.embed (e o))
        refine ⟨T ⊔ ℝ ∙ b, hST.trans le_sup_left, inferInstance, ?_, ?_⟩
        · exact controls_adjoin_coupled (primitiveControlClosure ρ)
              (primitiveControlClosure_closed ρ) T hw (word_seed_unit ρ w) hCT
              (native_word_neighbor_wedge ρ hd w a)
        · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)

theorem all_native_orbit_wedges (hd : DenseRange ρ.embed)
    (w v : List OmegaHaarAnchorIndex) :
    ExpControlled (primitiveControlClosure ρ)
        (planeWedge (ρ.wordEquiv w (ρ.embed (e o))) (ρ.wordEquiv v (ρ.embed (e o)))) := by
    let S : Submodule ℝ E := ℝ ∙ ρ.embed (e o)
    have he : ρ.embed (e o) ∈ S := Submodule.mem_span_singleton_self _
    obtain ⟨T,hST,hT,hCT,hw⟩ := adjoin_native_orbit_word ρ hd w S inferInstance he (control_root_span ρ)
    obtain ⟨P,hTP,_,hCP,hv⟩ := adjoin_native_orbit_word ρ hd v T hT (hST he) hCT
    exact hCP _ (hTP hw) _ hv

end CNNAComparison.PrimitiveClosure
