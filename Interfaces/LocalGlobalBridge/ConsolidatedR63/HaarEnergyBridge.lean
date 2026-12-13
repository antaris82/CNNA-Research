-- R63 research candidate: Haar classes explicitly provide the three energy
-- limits required by R62, without generalizing to arbitrary tail-tight fields.
import ConsolidatedR62.EnergyLimitCross

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

/-- The direct R62 polarized value coincides definitionally with the
    existing G550 Haar pairing, on the actual named Haar carrier. -/
theorem r63_haarDirectCrossValue_eq_pair
    (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    r62EnergyCrossValue
        (omegaHaarCompletion_energy p A)
        (omegaHaarCompletion_energy p B)
        (omegaHaarCompletion_energy p (omegaHaarCompletion_add p A B)) =
      omegaHaarCompletion_pair p A B := by
  rfl

/-- The three real energy convergence witnesses on the named Haar carrier.
    No blanket assertion about the full tail-tight carrier is made. -/
theorem r63_haarProvides_three_energy_limits
    (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) :
    let U := (omegaHaarNamedEnergyCompletion_pinned p A).potential
    let V := (omegaHaarNamedEnergyCompletion_pinned p B).potential
    r62EnergyConverges U (omegaHaarCompletion_energy p A) ∧
    r62EnergyConverges V (omegaHaarCompletion_energy p B) ∧
    r62EnergyConverges (fun x => U x + V x)
      (omegaHaarCompletion_energy p (omegaHaarCompletion_add p A B)) := by
  dsimp
  refine ⟨omegaHaarCompletion_exhaustion_converges p A,
    omegaHaarCompletion_exhaustion_converges p B, ?_⟩
  have hs := omegaHaarCompletion_exhaustion_converges p
    (omegaHaarCompletion_add p A B)
  rw [omegaHaarCompletion_add_pinned] at hs
  exact hs

#print axioms LocalStar.Rootless.r63_haarDirectCrossValue_eq_pair
#print axioms LocalStar.Rootless.r63_haarProvides_three_energy_limits
