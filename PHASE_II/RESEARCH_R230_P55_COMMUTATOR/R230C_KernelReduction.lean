import RESEARCH_R230_P55_COMMUTATOR.R230_CommutatorSupport

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r230C_J_zero (o : OmegaNode TreeN.zero) :
    r230J o (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero o := by
  have h := r230_J_scale o (omegaHaarCompletion_zero o) 𝟘
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
  exact h

theorem r230C_kernel_invariant (o : OmegaNode TreeN.zero)
    (F : OmegaHaarNamedEnergyCompletion o → OmegaHaarNamedEnergyCompletion o)
    (h : ∀ X, r230J o X = omegaHaarCompletion_add o (F (r230J o X)) (r230J o (F X)))
    (hF : F (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero o)
    (X : OmegaHaarNamedEnergyCompletion o) (hX : r230J o X = omegaHaarCompletion_zero o) :
    r230J o (F X) = omegaHaarCompletion_zero o := by
  have e := h X
  rw [hX,hF,omegaHaarCompletion_zero_add] at e
  exact e.symm

theorem r230C_P_kernel_invariant (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o)
    (hX : r230J o X = omegaHaarCompletion_zero o) :
    r230J o (r230P o X) = omegaHaarCompletion_zero o :=
  r230C_kernel_invariant o (r230P o) (r230_J_offdiagonal o)
    (omegaHaarCompletion_reminimize_zero o _) X hX

theorem r230C_Q_kernel_invariant (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o)
    (hX : r230J o X = omegaHaarCompletion_zero o) :
    r230J o (r230Q o X) = omegaHaarCompletion_zero o :=
  r230C_kernel_invariant o (r230Q o) (r230_J_offdiagonal_Q o)
    (omegaHaarCompletion_reminimize_zero o _) X hX

theorem r230C_commute_on_kernel (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o)
    (hX : r230J o X = omegaHaarCompletion_zero o) :
    r230P o (r230Q o X) = r230Q o (r230P o X) := by
  apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
  change r230C o X = omegaHaarCompletion_zero o
  rw [r230_C_from_J,hX,omegaHaarCompletion_scale_zeroVector]

theorem r230C_support_J (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230Support o (r230J o X) = r230J o X := by
  rw [r230_J_formula]
  exact r230_support_on_plane o _ _

theorem r230C_J_support (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230J o (r230Support o X) = r230J o X :=
  (r230_J_plane o _ _).trans (r230_J_formula o X).symm

theorem r230C_support_kernel_iff (o : OmegaNode TreeN.zero) (X : OmegaHaarNamedEnergyCompletion o) :
    r230Support o X = omegaHaarCompletion_zero o ↔ r230J o X = omegaHaarCompletion_zero o := by
  constructor
  · intro h
    rw [← r230C_J_support o X,h]
    exact r230C_J_zero o
  · intro h
    obtain ⟨h1,h2⟩ := (r230_J_kernel_coefficients o X).mp h
    unfold r230Support r230Plane omegaHaarSpectralPlane
    rw [h1,h2]
    simp only [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

end LocalStar.Rootless
