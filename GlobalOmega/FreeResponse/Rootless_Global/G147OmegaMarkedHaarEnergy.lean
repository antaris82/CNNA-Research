import Rootless_Global.G146OmegaHaarGroupMerge
import Rootless_Global.G133OmegaMarkedStarEnergy
import Rootless_Global.G16SiblingFiniteCuts

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The observed voltages of the actually chosen primitive Ω-children. -/
def omegaMarkedHaarTrace (v : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (c : TreeN) : QStar :=
  U (omegaStep TreeN.zero v c)

/-- No radial height or geometry has been identified with voltage: this
is the finite mean of potential VALUES at the selected children. -/
def omegaMarkedHaarMean (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (U : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaFiniteMean cs (omegaMarkedHaarTrace v U)

/-- Longitudinal potential difference from this primitive Ω-center. -/
def omegaMarkedHaarLongitudinal (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (U : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaHaarLongitudinal cs (omegaMarkedHaarTrace v U) (U v)

/-- A marked transverse detail; its selected finite sum is zero. -/
def omegaMarkedHaarDetail (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (U : OmegaNode TreeN.zero → QStar)
    (c : TreeN) : QStar :=
  omegaHaarTransverse cs (omegaMarkedHaarTrace v U) c

/-- Reconstruction along every actual marked primitive Ω-step. -/
theorem omegaMarkedHaar_reconstruct
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (U : OmegaNode TreeN.zero → QStar) (c : TreeN) :
    U v + (omegaMarkedHaarLongitudinal v cs U +
      omegaMarkedHaarDetail v cs U c) =
        U (omegaStep TreeN.zero v c) :=
  omegaHaar_reconstruct cs (omegaMarkedHaarTrace v U) (U v) c

/-- A selected finite family has transverse sum zero, independently of
its location on Ω. -/
theorem omegaMarkedHaar_detail_sum_zero
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs)
    (U : OmegaNode TreeN.zero → QStar) :
    sumL cs (omegaMarkedHaarDetail v cs U) = 𝟘 :=
  omegaHaar_transverse_balance cs hne (omegaMarkedHaarTrace v U)

/-- This is an identity of the ACTUAL primitive unit-edge energy with the
finite Haar energy, not a statement about the globally reduced DtN. -/
theorem omegaMarkedHaar_energy_decomposition
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaMarkedStarEnergy v cs U =
      omegaHaarVariance cs (omegaMarkedHaarTrace v U) +
        omegaHaarLongEnergy cs (omegaMarkedHaarTrace v U) (U v) := by
  have hPrimitive : omegaMarkedStarEnergy v cs U =
      sumL cs (fun c =>
        (U v + -omegaMarkedHaarTrace v U c) *
          (U v + -omegaMarkedHaarTrace v U c)) := by
    unfold omegaMarkedStarEnergy omegaMarkedStarEdges omegaEnergyOn
    rw [omegaSiblingSumMap]
    rfl
  rw [hPrimitive]
  exact omegaHaar_energy_decomposition cs hne
    (omegaMarkedHaarTrace v U) (U v)

/-- Free elimination of the marked center is exactly the transverse
variance, but does not delete the actual center from primitive Ω. -/
theorem omegaMarkedHaar_free_center_min
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs)
    (U : OmegaNode TreeN.zero → QStar) (z : QStar) :
    omegaHaarVariance cs (omegaMarkedHaarTrace v U) ≤
      sumL cs (fun c =>
        (z + -omegaMarkedHaarTrace v U c) *
          (z + -omegaMarkedHaarTrace v U c)) :=
  omegaFiniteMean_min cs hne (omegaMarkedHaarTrace v U) z

/-- Two groups at the same primitive center have a nonnegative
between-group mode after joint elimination. -/
theorem omegaMarkedHaar_two_groups
    (v : OmegaNode TreeN.zero) (cs ds : List TreeN)
    (hcs : ∃ c, InL c cs) (hds : ∃ d, InL d ds)
    (U : OmegaNode TreeN.zero → QStar) :
    omegaHaarVariance (appL cs ds) (omegaMarkedHaarTrace v U) =
      omegaHaarWithinTwo cs ds (omegaMarkedHaarTrace v U) +
        omegaHaarBetweenTwo cs ds (omegaMarkedHaarTrace v U) :=
  omegaHaar_merged_variance cs ds hcs hds (omegaMarkedHaarTrace v U)

end Rootless
end LocalStar
