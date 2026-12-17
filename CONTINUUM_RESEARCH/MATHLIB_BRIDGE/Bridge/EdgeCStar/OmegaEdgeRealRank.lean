import Bridge.EdgeCStar.OmegaEdgeRealOperators
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
-- CL-23 (claim afdbe38691664ecdaa90a8572f61037e): accepted candidate file candidates/CL-23/750b3db12c094864b6c10e8707029dcc/OmegaEdgeRealRank.lean, body verbatim; integrated as comparison module Bridge.EdgeCStar.OmegaEdgeRealRank.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy
open scoped InnerProductSpace

namespace CNNAComparison
noncomputable section

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "V" => OmegaRealHilbert
local notation "A" => V →L[ℝ] V
local notation "ρ" => omegaRealEmbed p
local notation "P" => omegaRealSector p

private theorem omega_embed_neg (x : H) :
    ρ (omegaHaarCompletion_neg p x) = -ρ x := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm, ← omega_real_embed_add, omegaHaarCompletion_add_neg_cancel, omega_real_embed_zero]

def omegaRealCommutator (a d : OmegaHaarAnchorIndex) : A := P a * P d - P d * P a

theorem omega_real_commutator_apply (a d : OmegaHaarAnchorIndex) (x : H) :
    omegaRealCommutator p a d (ρ x) = ρ (omegaHaarCompletion_commutator p a d x) := by
    change P a (P d (ρ x)) - P d (P a (ρ x)) = _
    rw [omega_real_sector_apply, omega_real_sector_apply,
      omega_real_sector_apply, omega_real_sector_apply]
    unfold omegaHaarCompletion_commutator omegaHaarCompletion_difference
    rw [omega_real_embed_add, omega_embed_neg, sub_eq_add_neg]

private theorem omega_real_plane (a d : OmegaHaarAnchorIndex) (D : R252RankData p a d)
    (x y : TreeRStar) :
    ρ (r252Plane D x y) = realValue x • ρ D.U + realValue y • ρ (r252V D) := by
    unfold r252Plane omegaHaarSpectralPlane
    rw [omega_real_embed_add, omega_real_embed_scale, omega_real_embed_scale]

theorem omega_real_commutator_cross_rank (a d : OmegaHaarAnchorIndex) (D : R252RankData p a d) :
    Module.Finite ℝ (LinearMap.range (omegaRealCommutator p a d).toLinearMap) ∧
      Module.finrank ℝ (LinearMap.range (omegaRealCommutator p a d).toLinearMap) = 2 := by
    classical
    let u : Fin 2 → V := ![ρ D.U,ρ (r252V D)]
    let S := Submodule.span ℝ (Set.range u)
    let : Module.Finite ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
    let T := omegaRealCommutator p a d
    have hu : LinearIndependent ℝ u := by
        apply linearIndependent_fin2.mpr
        constructor
        · intro h
          have he : ρ (r252Plane D 𝟘 𝟙) = ρ (r252Plane D 𝟘 𝟘) := by
              rw [omega_real_plane, omega_real_plane, real_zero, real_one, zero_smul,
                zero_smul, one_smul]
              change 0 + u 1 = 0 + (0 : V)
              rw [h]
          have he := (r252_plane_injective D _ _ _ _ (omega_real_embed_injective p he)).2
          have hb := congrArg realValue he
          rw [real_one, real_zero] at hb
          exact one_ne_zero hb
        · intro r hr
          have he : ρ (r252Plane D 𝟘 (realInput r)) = ρ (r252Plane D 𝟙 𝟘) := by
              rw [omega_real_plane, omega_real_plane, realInput_spec, real_zero, real_one,
                zero_smul, zero_smul, one_smul, zero_add, add_zero]
              exact hr
          have he := (r252_plane_injective D _ _ _ _ (omega_real_embed_injective p he)).1
          have hb := congrArg realValue he
          rw [real_zero, real_one] at hb
          exact zero_ne_one hb
    have hS : LinearMap.range T.toLinearMap = S := by
        apply le_antisymm
        · rintro _ ⟨v,rfl⟩
          apply (omega_real_embed_dense p).induction_on (p := fun v => T v ∈ S) v
            ((Submodule.closed_of_finiteDimensional S).preimage T.continuous)
          intro x
          change omegaRealCommutator p a d (ρ x) ∈ S
          rw [omega_real_commutator_apply]
          obtain ⟨r,s,hs⟩ := (r252_C_image D _).mp ⟨x,rfl⟩
          rw [hs, omega_real_plane]
          exact S.add_mem (S.smul_mem _ (Submodule.subset_span (Set.mem_range_self (0 : Fin 2))))
            (S.smul_mem _ (Submodule.subset_span (Set.mem_range_self (1 : Fin 2))))
        · apply Submodule.span_le.mpr
          rintro _ ⟨i,rfl⟩
          have hp (s t : TreeRStar) : ρ (r252Plane D s t) ∈ LinearMap.range T.toLinearMap := by
              obtain ⟨x,hx⟩ := (r252_C_image D _).mpr ⟨s,t,rfl⟩
              exact ⟨ρ x, (omega_real_commutator_apply p a d x).trans (congrArg ρ hx)⟩
          fin_cases i
          · have h := hp 𝟙 𝟘
            rw [omega_real_plane, real_one, real_zero, one_smul, zero_smul, add_zero] at h
            exact h
          · have h := hp 𝟘 𝟙
            rw [omega_real_plane, real_one, real_zero, one_smul, zero_smul, zero_add] at h
            exact h
    change Module.Finite ℝ (LinearMap.range T.toLinearMap) ∧ _
    rw [hS]
    refine ⟨inferInstance,?_⟩
    rw [finrank_span_eq_card hu, Fintype.card_fin]

theorem omega_real_commutator_rank_dichotomy (a d : OmegaHaarAnchorIndex) :
    Module.Finite ℝ (LinearMap.range (omegaRealCommutator p a d).toLinearMap) ∧
      (omegaRealCommutator p a d = 0 ∨
        Module.finrank ℝ (LinearMap.range (omegaRealCommutator p a d).toLinearMap) = 2) := by
    rcases r251_sector_cases a d with hab | hba | hd | ha | hd
    · have hzero : omegaRealCommutator p a d = 0 := by
        apply omega_real_extend_unique p
        intro x
        rw [omega_real_commutator_apply, omegaHaarCompletion_commutator_nested_zero p a d hab,
          omega_real_embed_zero, zero_apply]
      rw [hzero, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
      exact ⟨inferInstance, Or.inl rfl⟩
    · have hzero : omegaRealCommutator p a d = 0 := by
        apply omega_real_extend_unique p
        intro x
        rw [omega_real_commutator_apply]
        unfold omegaHaarCompletion_commutator
        rw [omegaHaarCompletion_reminimize_nested_up p d a hba,
          omegaHaarCompletion_reminimize_nested_down p d a hba]
        rw [show omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p d x)
          (omegaHaarCompletion_reminimize p d x) = omegaHaarCompletion_zero p from
          (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
          omega_real_embed_zero, zero_apply]
      rw [hzero, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
      exact ⟨inferInstance, Or.inl rfl⟩
    · have hzero : omegaRealCommutator p a d = 0 := by
        apply omega_real_extend_unique p
        intro x
        rw [omega_real_commutator_apply]
        unfold omegaHaarCompletion_commutator
        rw [omegaHaarCompletion_reminimize_disjoint_zero p a d x hd,
          omegaHaarCompletion_reminimize_disjoint_zero p d a x (fun e => (hd e).symm)]
        rw [show omegaHaarCompletion_difference p (omegaHaarCompletion_zero p)
          (omegaHaarCompletion_zero p) = omegaHaarCompletion_zero p from
          (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
          omega_real_embed_zero, zero_apply]
      rw [hzero, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
      exact ⟨inferInstance, Or.inl rfl⟩
    · obtain ⟨D⟩ := r252_cross_rank_at p a d ha
      obtain ⟨hr, hd⟩ := omega_real_commutator_cross_rank p a d D
      exact ⟨hr,Or.inr hd⟩
    · obtain ⟨D⟩ := r252_cross_rank_at p d a hd
      obtain ⟨hr, hh⟩ := omega_real_commutator_cross_rank p d a D
      have he : omegaRealCommutator p a d = -omegaRealCommutator p d a := by
          unfold omegaRealCommutator
          exact (neg_sub _ _).symm
      rw [he, ContinuousLinearMap.toLinearMap_neg, LinearMap.range_neg]
      exact ⟨hr,Or.inr hh⟩

theorem omega_real_commutator_compact (a d : OmegaHaarAnchorIndex) :
    IsCompactOperator (omegaRealCommutator p a d : V → V) := by
    let T := omegaRealCommutator p a d
    let R := LinearMap.range T.toLinearMap
    let : Module.Finite ℝ R := (omega_real_commutator_rank_dichotomy p a d).1
    let F : V →L[ℝ] R := T.codRestrict R (fun x => ⟨x,rfl⟩)
    exact (isCompactOperator_of_locallyCompactSpace_dom F).clm_comp R.subtypeL

def omegaRealSectorAlgebra : Subalgebra ℝ A := Algebra.adjoin ℝ (Set.range P)

section CompactExtension
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
variable {ι : Type*} (gen : ι → X →L[𝕜] X)
local notation "End" => X →L[𝕜] X

private def compactComm (f g : End) : Prop := IsCompactOperator ((f*g-g*f : End) : X → X)

omit [CompleteSpace X] in
private theorem compactComm_swap {f g : End} (h : compactComm f g) : compactComm g f := by
    unfold compactComm at *
    rw [← neg_sub]
    exact h.neg

omit [CompleteSpace X] in
private theorem compactComm_extend (f : End)
    (h : ∀ a, compactComm f (gen a)) (g : End) (hg : g ∈ Algebra.adjoin 𝕜 (Set.range gen)) :
    compactComm f g := by
    induction hg using Algebra.adjoin_induction with
    | mem g hg =>
        obtain ⟨a,rfl⟩ := hg
        exact h a
    | algebraMap r =>
        unfold compactComm
        rw [← (Algebra.commutes r f), sub_self]
        exact isCompactOperator_zero
    | add g k _ _ hg hk =>
        unfold compactComm at *
        rw [show f * (g+k) - (g+k)*f = (f*g-g*f)+(f*k-k*f) by noncomm_ring]
        exact hg.add hk
    | mul g k _ _ hg hk =>
        unfold compactComm at *
        rw [show f*(g*k)-(g*k)*f = (f*g-g*f)*k + g*(f*k-k*f) by
          rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
          abel]
        exact (hg.comp_clm k).add (hk.clm_comp g)

omit [CompleteSpace X] in
theorem sector_algebra_compact_commutator
    (hc : ∀ a b, IsCompactOperator ((gen a * gen b - gen b * gen a : End) : X → X))
    (f g : End) (hf : f ∈ Algebra.adjoin 𝕜 (Set.range gen)) (hg : g ∈ Algebra.adjoin 𝕜 (Set.range gen)) :
    IsCompactOperator ((f*g-g*f : End) : X → X) := by
    apply compactComm_extend gen f ?_ g hg
    intro a
    apply compactComm_swap
    apply compactComm_extend gen (gen a) ?_ f hf
    intro d
    exact hc a d

theorem sector_normClosure_compact_commutator
    (hcomm : ∀ a b, IsCompactOperator ((gen a * gen b - gen b * gen a : End) : X → X))
    (f g : End) (hf : f ∈ closure (Algebra.adjoin 𝕜 (Set.range gen) : Set End))
    (hg : g ∈ closure (Algebra.adjoin 𝕜 (Set.range gen) : Set End)) :
    IsCompactOperator ((f*g-g*f : End) : X → X) := by
    have hc (x : End) : IsClosed {y : End | compactComm x y} := by
        exact isClosed_setOfPred_isCompactOperator.preimage
          ((continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const))
    apply (hc f).closure_subset_iff.mpr ?_ hg
    intro y hy
    apply compactComm_swap
    apply (hc y).closure_subset_iff.mpr ?_ hf
    intro x hx
    exact sector_algebra_compact_commutator gen hcomm y x hy hx

end CompactExtension

theorem omega_real_normClosure_commutator_compact (f g : A)
    (hf : f ∈ closure (omegaRealSectorAlgebra p : Set A))
    (hg : g ∈ closure (omegaRealSectorAlgebra p : Set A)) :
    IsCompactOperator ((f*g-g*f : A) : V → V) :=
    sector_normClosure_compact_commutator (omegaRealSector p) (omega_real_commutator_compact p)
      f g hf hg

end
end CNNAComparison
