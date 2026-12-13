import Rootless_Global.G515HaarLiftNames

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarRealLift_truncationFromMC (b : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (X : MC (omegaHaarFormNorm _ hq hp)) :
    OmegaPrimitiveTruncationData other (omegaHaarRealLift b root hq hp z label hl (cls X)) := by
  let Y := omegaHaarFormBalanceMC hq hp X
  have hY : ∀ n, OmegaHaarFiniteBalanced (Y.seq n) := fun n => omegaHaarBalancePot_balanced hq (X.seq n)
  let U := omegaHaarRealLift b root hq hp z label hl (cls X)
  let E := omegaHaarFormEnergyValue hq hp (omegaHaarFormBalanceProjection hq hp (cls X))
  let c := omegaHaarFormEnergyName hq hp Y
  have hc : TreeR.mkR c = E := omegaHaarFormEnergyName_rep hq hp Y
  have hE := omegaHaarRealLift_energy_exact b root hq hp z label hl (cls X)
  have hn := omegaHaarRealLift_nearProbes b root hq hp z label hl (cls X)
  change OmegaRealEnergyNearProbes U E at hn
  rw [← hc] at hn
  have hu : ∀ F, NodupL F → omegaRealEnergyOn U F ≤ TreeR.mkR c := by
    intro F hF
    rw [hc]
    exact hE.1 _ ⟨F,hF,rfl⟩
  exact omegaPrimitiveTruncation_of_locatedEnergy other U
    (omegaHaarRealLiftMC_edgeName b root hq hp Y hY z label hl)
    (omegaHaarRealLiftMC_edgeName_rep b root hq hp Y hY z label hl)
    (omegaHaarRealLiftMC_vertexName b root hq hp Y hY z label hl other)
    (omegaHaarRealLiftMC_vertexName_rep b root hq hp Y hY z label hl other) c hu hn

theorem omegaHaarRealLift_hasTruncationData (b : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    Nonempty (OmegaPrimitiveTruncationData other (omegaHaarRealLift b root hq hp z label hl x)) := by
  induction x using Quotient.ind with
  | _ X => exact ⟨omegaHaarRealLift_truncationFromMC b root other hq hp z label hl X⟩

theorem omegaHaarRealLift_hasSupData (b : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    Nonempty (TreeR.SupData (OmegaRealSampleEnergySet (omegaHaarRealLift b root hq hp z label hl x))) := by
  obtain ⟨D⟩ := omegaHaarRealLift_hasTruncationData b root other hq hp z label hl x
  exact ⟨omegaPrimitiveTruncation_supData other _ D⟩

theorem omegaHaarRealLift_crossSector_formDomain (b d : TreeN) (root other : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (hr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)))
    (hs : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (hposr : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ d)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (x : Comp (omegaHaarFormNorm _ hq hp)) :
    ∃ f : OmegaHaarCompletion _ hr, OmegaHaarTrackedFormDomain hr hs f ∧
      OmegaRealCylinderTraceOf hr other (omegaHaarRealLift b root hq hp z label hl x) f := by
  obtain ⟨D⟩ := omegaHaarRealLift_hasTruncationData b root other hq hp z label hl x
  exact omegaPrimitiveTruncation_formDomain d other hr hs hposr _ D

end Rootless
end LocalStar
