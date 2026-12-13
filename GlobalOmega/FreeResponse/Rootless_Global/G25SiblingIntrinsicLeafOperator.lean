import Rootless_Global.G21FiniteMeanProjection
import Rootless_Global.G20SiblingKirchhoff

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- Independently induced finite-leaf response: the negative of the
-- outward primitive flux at the selected terminal children.

def omegaSiblingLeafAction (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (g : OmegaNode TreeN.zero → QStar)
    (c : TreeN) : QStar :=
  omegaFiniteLeafProjection cs (fun d => g (omegaStep TreeN.zero v d)) c

theorem omegaSiblingLeafAction_eq_primitiveCurrent
    (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (g : OmegaNode TreeN.zero → QStar)
    (c : TreeN) (hc : InL c cs) :
    omegaSiblingLeafAction v cs g c =
      -omegaOutFlux TreeN.zero v
        (omegaSiblingMeanPotential v cs g) c := by
  have hf := omegaSiblingMeanPotential_flux_in v cs hcs g c hc
  unfold omegaSiblingLeafAction omegaFiniteLeafProjection
  rw [hf]
  exact (CRing.neg_sub'
    (g (omegaStep TreeN.zero v c)) (omegaSiblingMean v cs g)).symm

theorem omegaSiblingLeafAction_sum_zero
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (g : OmegaNode TreeN.zero → QStar) :
    sumL cs (omegaSiblingLeafAction v cs g) = 𝟘 := by
  exact omegaFiniteLeafProjection_balance cs hne
    (fun c => g (omegaStep TreeN.zero v c))

theorem omegaSiblingLeafAction_idempotent
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) (c : TreeN) :
    omegaFiniteLeafProjection cs (omegaSiblingLeafAction v cs g) c =
      omegaSiblingLeafAction v cs g c := by
  exact omegaFiniteLeafProjection_idempotent cs hne
    (fun d => g (omegaStep TreeN.zero v d)) c

theorem omegaSiblingLeafAction_kernel
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar)
    (hzero : ∀ c, InL c cs → omegaSiblingLeafAction v cs g c = 𝟘) :
    ∀ c, InL c cs →
      g (omegaStep TreeN.zero v c) = omegaSiblingMean v cs g := by
  exact omegaFiniteLeafProjection_kernel cs
    (fun d => g (omegaStep TreeN.zero v d)) hzero

theorem omegaSiblingMeanEnergy_leafQuadratic
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hne : ∃ c, InL c cs) (g : OmegaNode TreeN.zero → QStar) :
    omegaSiblingMeanEnergy v cs g =
      sumL cs (fun c => g (omegaStep TreeN.zero v c) *
        omegaSiblingLeafAction v cs g c) := by
  unfold omegaSiblingMeanEnergy omegaSiblingLeafAction omegaSiblingMean
  exact omegaFiniteLeafEnergy_quadratic cs hne
    (fun c => g (omegaStep TreeN.zero v c))

theorem omegaSiblingMeanEnergy_primitiveCurrentQuadratic
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaSiblingMeanEnergy v cs g =
      sumL cs (fun c => g (omegaStep TreeN.zero v c) *
        (-omegaOutFlux TreeN.zero v
          (omegaSiblingMeanPotential v cs g) c)) := by
  calc
    omegaSiblingMeanEnergy v cs g =
        sumL cs (fun c => g (omegaStep TreeN.zero v c) *
          omegaSiblingLeafAction v cs g c) :=
      omegaSiblingMeanEnergy_leafQuadratic v cs hne g
    _ = _ := by
      apply sumL_congr
      intro c hc
      rw [omegaSiblingLeafAction_eq_primitiveCurrent v cs hcs g c hc]

end Rootless
end LocalStar
