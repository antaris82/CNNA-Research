import Rootless_Global.G767NoncanonicalConcreteDischarges
import Rootless_Global.G557HaarCompletionModuleLaws
import LocalStar.TransverseAlternatingObstruction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace TransverseAlternating

/-- Concrete zero alternating bilinear map; no equivariance or nonzero assertion. -/
def r39AlternatingZero (b : TreeN) : AlternatingBilinear b where
  app := fun _ _ _ => 𝟘
  add_left := by
    intro x y z h
    exact (zero_add (𝟘 : QStar)).symm
  add_right := by
    intro x y z h
    exact (zero_add (𝟘 : QStar)).symm
  scale_left := by
    intro a x y h
    exact (mul_zero a).symm
  scale_right := by
    intro a x y h
    exact (mul_zero a).symm
  alt := by
    intro x h
    rfl

theorem r39AlternatingZero_app (b : TreeN) (x y : Transverse b) :
    (r39AlternatingZero b).app x y = ChildModule.zeroV := by
  funext h
  rfl

end TransverseAlternating

namespace Rootless

/-- A named Cauchy family constructs its tracked potential AND truncation certificate. -/
def r39TrackedHaarOfNamed (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaHaarTrackedPrimitiveEnergy p where
  potential := omegaHaarNamedEnergyLimit p A
  data := omegaHaarNamedEnergyLimit_truncation p A

/-- Construct the tracked zero from the explicit finite balanced stage. -/
def r39TrackedHaarZero (p : OmegaNode TreeN.zero) : OmegaHaarTrackedPrimitiveEnergy p :=
  let a : OmegaHaarAnchorIndex := ⟨p, TreeN.zero⟩
  let stage := omegaHaarFiniteNamedStage a Energy.FinPot.zero
    (omegaHaarFiniteBalanced_zero (TreeN.succ (TreeN.succ TreeN.zero)))
  r39TrackedHaarOfNamed p (omegaHaarNamedStage_constant p stage)

theorem r39TrackedHaarZero_nonempty (p : OmegaNode TreeN.zero) :
    Nonempty (OmegaHaarTrackedPrimitiveEnergy p) :=
  ⟨r39TrackedHaarZero p⟩

theorem r39TrackedHaarZero_pinned (p : OmegaNode TreeN.zero) :
    (r39TrackedHaarZero p).potential = omegaPinnedRealZero p := by
  change omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_zero p) =
    omegaPinnedRealZero p
  exact omegaHaarCompletion_zero_pinned p

end Rootless
end LocalStar

#print axioms LocalStar.TransverseAlternating.r39AlternatingZero_app
#print axioms LocalStar.Rootless.r39TrackedHaarZero_nonempty
#print axioms LocalStar.Rootless.r39TrackedHaarZero_pinned
