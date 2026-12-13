import Rootless_Global.G16SiblingFiniteCuts
import Rootless_Global.G0uPrimitiveResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

-- Global free response for every nonempty finite duplicate-free collection of
-- children of a single Omega vertex. The proof uses only primitive cuts and
-- the globally quantified primitive energy bound.

def omegaSiblingTerminals (v : OmegaNode TreeN.zero) (cs : List TreeN) :
    List (OmegaNode TreeN.zero) :=
  mapL (fun c => omegaStep TreeN.zero v c) cs

def omegaSiblingMean (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (g : OmegaNode TreeN.zero → QStar) : QStar :=
  omegaFiniteMean cs (fun c => g (omegaStep TreeN.zero v c))

def omegaSiblingMeanPotential (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (g : OmegaNode TreeN.zero → QStar) :
    OmegaNode TreeN.zero → QStar :=
  omegaSiblingFinitePotential v cs
    (fun c => g (omegaStep TreeN.zero v c)) (omegaSiblingMean v cs g)

def omegaSiblingMeanEnergy (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (g : OmegaNode TreeN.zero → QStar) : QStar :=
  sumL cs (fun c =>
    (omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c)) *
      (omegaSiblingMean v cs g + -g (omegaStep TreeN.zero v c)))

theorem omegaSiblingMeanPotential_terminal (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (g : OmegaNode TreeN.zero → QStar) (w : OmegaNode TreeN.zero)
    (hw : InL w (omegaSiblingTerminals v cs)) :
    omegaSiblingMeanPotential v cs g w = g w := by
  obtain ⟨c, hc, he⟩ := inL_mapL_inv hw
  rw [he]
  exact omegaSiblingFinitePotential_leaf v cs hcs
    (fun c => g (omegaStep TreeN.zero v c))
    (omegaSiblingMean v cs g) c hc

theorem omegaSiblingMeanPotential_globalBound (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaEnergyBound TreeN.zero (omegaSiblingMeanPotential v cs g)
      (omegaSiblingMeanEnergy v cs g) := by
  exact omegaSiblingFinitePotential_energyBound v cs hcs
    (fun c => g (omegaStep TreeN.zero v c)) (omegaSiblingMean v cs g)

theorem omegaSiblingMeanEnergy_minimal (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g V : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hTrace : ∀ w, InL w (omegaSiblingTerminals v cs) → V w = g w)
    (hM : omegaEnergyBound TreeN.zero V M) :
    omegaSiblingMeanEnergy v cs g ≤ M := by
  have hlt := omegaSiblingEnergy_lower_bound v cs hcs
    (fun c => g (omegaStep TreeN.zero v c)) V M hM
    (fun c hc => hTrace _ (inL_mapL (fun d => omegaStep TreeN.zero v d) hc))
  have hmin := omegaFiniteMean_min cs hne
    (fun c => g (omegaStep TreeN.zero v c)) (V v)
  exact TOField.le_trans hmin hlt

theorem omegaFiniteFreeResponse_finiteSiblings
    (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g
      (omegaSiblingMeanPotential v cs g)
      (omegaSiblingMeanEnergy v cs g) := by
  constructor
  · intro w hw
    exact omegaSiblingMeanPotential_terminal v cs hcs g w hw
  · constructor
    · exact omegaSiblingMeanPotential_globalBound v cs hcs g
    · intro V M hTrace hM
      exact omegaSiblingMeanEnergy_minimal v cs hcs hne g V M hTrace hM

theorem omegaFiniteFreeResponse_finiteSiblings_exists
    (v : OmegaNode TreeN.zero)
    (cs : List TreeN) (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar, ∃ E : QStar,
      OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E := by
  exact ⟨omegaSiblingMeanPotential v cs g, omegaSiblingMeanEnergy v cs g,
    omegaFiniteFreeResponse_finiteSiblings v cs hcs hne g⟩

end Rootless
end LocalStar
