import Phase3_0002.Approximation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "δ" => r73HaarSqDist p

theorem p3aq_compression_energy_account (P T : R165Endo p)
    (hp : R165SelfAdjoint p P) (hi : ∀ X, P (P X) = P X)
    (ht : ∀ X, E (T X) = E X) (X : H) :
    (E (P (T (P X))) + E (D (T (P X)) (P (T (P X))))) + E (D X (P X)) = E X := by
  calc
    _ = E (T (P X)) + E (D X (P X)) :=
      congrArg (fun y : TreeR QStar => y + E (D X (P X))) (p3_projection_energy_split p P hp hi (T (P X)))
    _ = E (P X) + E (D X (P X)) := by rw [ht (P X)]
    _ = E X := p3_projection_energy_split p P hp hi X

theorem p3aq_compression_no_output_loss_iff (P T : R165Endo p)
    (hp : R165SelfAdjoint p P) (hi : ∀ X, P (P X) = P X)
    (ht : ∀ X, E (T X) = E X) (X : H) :
    E (P X) = E (P (T (P X))) ↔ T (P X) = P (T (P X)) := by
  have h := (p3_projection_energy_split p P hp hi (T (P X))).symm
  rw [ht (P X)] at h
  constructor
  · intro he
    rw [he] at h
    have hz := CRing.add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [← omegaHaarCompletion_pair_self] at hz
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp ((omegaHaarCompletion_pair_definite p _).mp hz)
  · intro he
    have hz := (omegaHaarCompletion_difference_zero_iff p _ _).mpr he
    rw [hz,← omegaHaarCompletion_pair_self p (omegaHaarCompletion_zero p),omegaHaarCompletion_pair_zero_left,add_zero] at h
    exact h

theorem p3aq_commuting_compression_exact (P T : R165Endo p)
    (hi : ∀ X, P (P X) = P X) (hc : ∀ X, P (T X) = T (P X))
    (ht : ∀ X Y, δ (T X) (T Y) = δ X Y) (X : H) :
    δ (T X) (P (T (P X))) = δ X (P X) := by
  rw [hc (P X),hi X,ht X (P X)]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3aq_compression_energy_account
#print axioms LocalStar.Rootless.p3aq_compression_no_output_loss_iff
#print axioms LocalStar.Rootless.p3aq_commuting_compression_exact
