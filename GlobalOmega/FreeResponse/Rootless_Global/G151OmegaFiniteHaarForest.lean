import Rootless_Global.G147OmegaMarkedHaarEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The actual primitive oriented edges of finitely many Ω-star views.
The `bindL` does not deduplicate. -/
def omegaHaarForestEdges
    (stars : List (OmegaNode TreeN.zero × List TreeN)) :
    List (OmegaOrientedEdge TreeN.zero) :=
  bindL (fun p => omegaMarkedStarEdges p.1 p.2) stars

/-- The total energy counted on the primitive edge list. -/
def omegaHaarForestEnergy
    (stars : List (OmegaNode TreeN.zero × List TreeN))
    (U : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaEnergyOn TreeN.zero U (omegaHaarForestEdges stars)

/-- Primitive-edge energy agrees with the sum of all selected center
stars, without introducing independent center values. -/
theorem omegaHaarForestEnergy_sum
    (stars : List (OmegaNode TreeN.zero × List TreeN))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaHaarForestEnergy stars U =
      sumL stars (fun p => omegaMarkedStarEnergy p.1 p.2 U) := by
  unfold omegaHaarForestEnergy omegaHaarForestEdges omegaEnergyOn
  rw [sumL_bindL]
  rfl

/-- For arbitrary nonempty selected stars, the Haar longitudinal and
transverse contributions add exactly to the ORIGINAL primitive energy.
If a selected edge occurs more than once, the list energy also counts it
more than once; a duplicate-free cover is the physically valid case. -/
theorem omegaHaarForestEnergy_decomposition
    (stars : List (OmegaNode TreeN.zero × List TreeN))
    (hne : ∀ p, InL p stars → ∃ c, InL c p.2)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaHaarForestEnergy stars U =
      sumL stars (fun p =>
        omegaHaarVariance p.2 (omegaMarkedHaarTrace p.1 U) +
        omegaHaarLongEnergy p.2 (omegaMarkedHaarTrace p.1 U) (U p.1)) := by
  calc
    omegaHaarForestEnergy stars U =
        sumL stars (fun p => omegaMarkedStarEnergy p.1 p.2 U) :=
      omegaHaarForestEnergy_sum stars U
    _ = _ := by
      apply sumL_congr
      intro p hp
      exact omegaMarkedHaar_energy_decomposition p.1 p.2
        (hne p hp) U

/-- A physically duplicate-free finite collection of marked primitive
Ω-stars. Shared vertices are allowed. -/
structure OmegaHaarFiniteCover where
  stars : List (OmegaNode TreeN.zero × List TreeN)
  edges_nodup : NodupL (omegaHaarForestEdges stars)
  stars_nonempty : ∀ p, InL p stars → ∃ c, InL c p.2

/-- The exact energy theorem specialised to a genuine primitive-edge
cover; no new weight, ground, or finite-degree assumption is inserted. -/
theorem omegaHaarFiniteCover_energy
    (C : OmegaHaarFiniteCover)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero U (omegaHaarForestEdges C.stars) =
      sumL C.stars (fun p =>
        omegaHaarVariance p.2 (omegaMarkedHaarTrace p.1 U) +
        omegaHaarLongEnergy p.2 (omegaMarkedHaarTrace p.1 U) (U p.1)) :=
  omegaHaarForestEnergy_decomposition C.stars C.stars_nonempty U

/-- There is no dependence on the bracket order used to concatenate
finite groups of marked primitive edges, while operator histories may
still be noncommutative. -/
theorem omegaHaarForestEnergy_assoc
    (A B C : List (OmegaNode TreeN.zero × List TreeN))
    (U : OmegaNode TreeN.zero → QStar) :
    omegaHaarForestEnergy (appL (appL A B) C) U =
      omegaHaarForestEnergy (appL A (appL B C)) U := by
  rw [appL_assoc]

end Rootless
end LocalStar
