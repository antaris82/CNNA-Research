import Rootless_Global.G279PinnedDipoleLimitIdentification
import Rootless_Global.G0j44GaugeTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- An explicit nested finite-cut exhaustion together with a *given* exterior
    energy modulus. There is no theorem here assigning a modulus to all
    globally bounded-energy potentials. -/
structure OmegaCertifiedCut (U : OmegaNode TreeN.zero → QStar) where
  cuts : TreeN → List (OmegaOrientedEdge TreeN.zero)
  nodup : ∀ n, NodupL (cuts n)
  nested : ∀ n m, TreeN.PathLE n m →
    ∀ e, InL e (cuts n) → InL e (cuts m)
  modulus : TreeN → TreeN
  tail : OmegaPrimitiveCutTailMod U cuts modulus

/-- The existing real limit construction applied to an explicitly certified
    finite-edge approximation of U. -/
def omegaCertifiedCutLimit
    (a : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (C : OmegaCertifiedCut U) : OmegaPinnedRealEnergyCarrier a :=
  omegaTrackedRationalLimit
    (omegaPrimitiveCutTrackedData a U C.cuts C.nodup C.nested C.modulus C.tail) a

/-- R98 identifies every certified completion with its rational potential
    after subtracting the *actual* anchor value. -/
theorem omegaCertifiedCutLimit_identified
    (a : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (C : OmegaCertifiedCut U) :
    omegaCertifiedCutLimit a U C = omegaPinnedRationalPotential a U hU :=
  (omegaPrimitiveCutTrackedLimit_identified a U hU
    C.cuts C.nodup C.nested C.modulus C.tail).symm

/-- Two different admissible cut schemes and moduli for the *same* U define
    precisely the same anchored real energy potential. -/
theorem omegaCertifiedCutLimit_certificate_independent
    (a : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (C D : OmegaCertifiedCut U) :
    omegaCertifiedCutLimit a U C = omegaCertifiedCutLimit a U D := by
  calc
    omegaCertifiedCutLimit a U C = omegaPinnedRationalPotential a U hU :=
      omegaCertifiedCutLimit_identified a U hU C
    _ = omegaCertifiedCutLimit a U D :=
      (omegaCertifiedCutLimit_identified a U hU D).symm

/-- A rational pinned potential is covariant under the already implemented
    change of observation anchor; the additive correction is not omitted. -/
theorem omegaPinnedRational_rebase
    (a b : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) :
    omegaPinnedRealRebase (omegaPinnedRationalPotential a U hU) b =
      omegaPinnedRationalPotential b U hU := by
  apply omegaPinnedReal_ext
  intro v
  change (TreeR.ofQ (U v) + -TreeR.ofQ (U a)) +
      -(TreeR.ofQ (U b) + -TreeR.ofQ (U a)) =
      TreeR.ofQ (U v) + -TreeR.ofQ (U b)
  exact CRing.sub_sub_sub_cancel _ _ _

/-- Both the cut certificate and the anchor may change: only the gauge does.
    In particular the observation coherence is already exact on this domain. -/
theorem omegaCertifiedCutLimit_rebase
    (a b : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U)
    (C D : OmegaCertifiedCut U) :
    omegaPinnedRealRebase (omegaCertifiedCutLimit a U C) b =
      omegaCertifiedCutLimit b U D := by
  calc
    omegaPinnedRealRebase (omegaCertifiedCutLimit a U C) b =
        omegaPinnedRealRebase (omegaPinnedRationalPotential a U hU) b := by
          rw [omegaCertifiedCutLimit_identified a U hU C]
    _ = omegaPinnedRationalPotential b U hU :=
      omegaPinnedRational_rebase a b U hU
    _ = omegaCertifiedCutLimit b U D :=
      (omegaCertifiedCutLimit_identified b U hU D).symm

end Rootless
end LocalStar
