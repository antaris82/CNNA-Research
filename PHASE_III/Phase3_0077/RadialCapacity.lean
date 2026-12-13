import Phase3_0076.RadialLimit
import Phase3_0007.PairedSeries
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "j" => (TreeN.succ b)
local notation "V" => (fun H => omegaRadialVariation root j H (omegaGeometricVariationProfile j))
local notation "X" => (p3bxRadialVector p root j)
local notation "L" => (p3bzRadialLimit p root b)
local notation "e" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "C" => (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p e))
local notation "D" => (omegaHaarCompletion_difference p)
local notation "E" => (omegaHaarCompletion_energy p)
local notation "W" => (fun H x => omegaRootConeIndicator root x + -V H x)
local notation "c" => ((𝟙 : QStar) + -inv (omegaNoteArity j))
local notation "t" => (fun H => omegaNoteDecay j (TreeN.succ (TreeN.succ H)))

private theorem cone_drop (f : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p C).potential f =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero (omegaRootConeIndicator root) f) := by
  rw [← r164EdgeCoord_drop]
  change omegaHaarCompletion_pair p C (r163EdgeUnit p f) = _
  rw [omegaHaarCompletion_pair_scale_left]
  by_cases h : f = e
  · subst f
    rw [r163EdgeUnit_pair_self,mul_one]
    unfold omegaRootConeIndicator
    rw [omegaPrimitiveCutPotential_drop,zero_add,TreeR.ofQ_neg,TreeR.ofQ_one]
  · rw [r163EdgeUnit_pair_distinct p e f h,mul_zero]
    unfold omegaRootConeIndicator
    rw [omegaPrimitiveCutPotential_noExterior _ _ _ _ _ h,TreeR.ofQ_zero]

private theorem residual_drop (H : TreeN) (f : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (D C (X H))).potential f =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero (W H) f) := by
  rw [omegaHaarCompletion_difference_pinned,omegaRealEdgeDrop_sub,cone_drop p root,
    ← r164EdgeCoord_drop p (X H),p3bx_radial_vector_coordinate,
    omegaEdgeDrop_sub_potentials,TreeR.ofQ_add,TreeR.ofQ_neg]

theorem p3ca_radial_stage_capacity_energy (H : TreeN) :
    E (D C (X H)) = TreeR.ofQ (c + t H) := by
  let F := omegaRadialCarrier root j H
  have hS : ∀ f, ¬ InL f F → omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (D C (X H))).potential f = 𝟘 := by
    intro f hf
    rw [residual_drop p root b]
    have he : f ≠ e := fun h => hf (Or.inl h)
    have hz := omegaPrimitiveCutPotential_noExterior (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟘 𝟙 f he
    change omegaEdgeDrop TreeN.zero (omegaRootConeIndicator root) f = 𝟘 at hz
    rw [omegaEdgeDrop_sub_potentials,hz,omegaRadialVariation_drop_off_carrier root j H _ f hf,neg_zero,add_zero,TreeR.ofQ_zero]
  rw [r163Completion_energy_on_support p _ F (omegaRadialCarrier_nodup root j H) hS]
  have he : omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p (D C (X H))).potential F =
      TreeR.ofQ (omegaEnergyOn TreeN.zero (W H) F) := by
    rw [← omegaRealEnergyOn_ofQ]
    apply omegaRealEnergyOn_eq_of_drops
    intro f
    rw [residual_drop p root b,omegaRealEdgeDrop_ofQ]
  rw [he]
  exact congrArg TreeR.ofQ (omegaExactPrimitiveEnergy_unique TreeN.zero (W H) _ _
    (omegaRadialConeError_exact_carrier root j H _) (omegaGeometricVariation_energy_exact root j H))

private theorem residual_sqdist (A B Z : OmegaHaarNamedEnergyCompletion p) :
    r73HaarSqDist p (D Z A) (D Z B) = r73HaarSqDist p B A := by
  unfold r73HaarSqDist
  have he : D (D Z A) (D Z B) = D B A := by
    apply omegaHaarCompletion_pair_ext p
    intro Y
    simp only [omegaHaarCompletion_pair_difference_right,neg_add,neg_neg]
    rw [add_add_add_comm,add_neg_cancel,zero_add,add_comm]
  rw [he]

theorem p3ca_radial_residual_converges : OmegaHaarCompletionConverges p (fun H => D C (X H)) (D C L) := by
  apply (r73_haarConverges_iff_sqDist p _ _).2
  intro k
  obtain ⟨N,hN⟩ := (r73_haarConverges_iff_sqDist p X L).1 (p3bz_radial_limit_converges p root b) k
  refine ⟨N,fun n hn => ?_⟩
  rw [residual_sqdist p L (X n) C,p3g_sqdist_symm p (X n) L]
  exact hN n hn

theorem p3ca_radial_capacity_scalar_limit : TreeR.ConvergesTo (fun H => TreeR.ofQ (c + t H)) (TreeR.ofQ c) := by
  intro k
  refine ⟨k,fun H hH => ?_⟩
  apply TreeR.rclose_ofQ
  rw [add_right_comm c (t H) (-c),add_neg_cancel,zero_add,TOField.abs_of_zero_le (omegaNoteDecay_nonneg j _)]
  exact TOField.le_trans (omegaNoteBranching_decay_le_eps b _) (eps_le_eps (TreeN.le_trans hH
    (TreeN.le_trans (TreeN.le_succ H) (TreeN.le_succ (TreeN.succ H)))))

theorem p3ca_radial_capacity_attained : E (D C L) = TreeR.ofQ c := by
  have h := p3g_strong_energy_converges p _ _ (p3ca_radial_residual_converges p root b)
  have he : (fun H => E (D C (X H))) = fun H => TreeR.ofQ (c + t H) :=
    funext (p3ca_radial_stage_capacity_energy p root b)
  rw [he] at h
  exact TreeR.limit_unique h (p3ca_radial_capacity_scalar_limit b)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ca_radial_stage_capacity_energy
#print axioms LocalStar.Rootless.p3ca_radial_residual_converges
#print axioms LocalStar.Rootless.p3ca_radial_capacity_scalar_limit
#print axioms LocalStar.Rootless.p3ca_radial_capacity_attained
