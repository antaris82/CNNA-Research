import Rootless_Global.G349RationalStrongLiftCriterion
import Rootless_Global.G304FiniteSupportEnergyLimit
import Rootless_Global.G232FiniteEdgeIntegral

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

structure OmegaNestedRationalEdgeCode (D : OmegaNestedRealEdgeData) where
  coeff : TreeN → OmegaOrientedEdge TreeN.zero → QStar
  error : ∀ n, SComplex.sumRL (D.cut n) (fun e =>
    (D.value e + -TreeR.ofQ (coeff n e)) * (D.value e + -TreeR.ofQ (coeff n e))) ≤
      TreeR.ofQ (eps (K := QStar) n)

def omegaNestedRationalEdgePotential (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (R : OmegaNestedRationalEdgeCode D) (n : TreeN) :
    OmegaNode TreeN.zero → QStar :=
  omegaFiniteEdgeIntegral a (D.cut n) (R.coeff n)

theorem omegaNestedRationalEdgePotential_bounded (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (R : OmegaNestedRationalEdgeCode D) (n : TreeN) :
    omegaBoundedEnergy TreeN.zero (omegaNestedRationalEdgePotential a D R n) :=
  ⟨_, omegaFiniteEdgeIntegral_energyBound a (D.cut n) (D.nodup n) (R.coeff n)⟩

theorem omegaNestedRationalEdgePotential_pinned_drop (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (R : OmegaNestedRationalEdgeCode D) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaPinnedRationalPotential a (omegaNestedRationalEdgePotential a D R n)
      (omegaNestedRationalEdgePotential_bounded a D R n)).potential e =
      TreeR.ofQ (omegaEdgeDrop TreeN.zero (omegaNestedRationalEdgePotential a D R n) e) := by
  change omegaRealEdgeDrop (fun v => TreeR.ofQ (omegaNestedRationalEdgePotential a D R n v) +
    -TreeR.ofQ (omegaNestedRationalEdgePotential a D R n a)) e = _
  rw [omegaRealEdgeDrop_shift, omegaRealEdgeDrop_ofQ]

def omegaNestedRationalEdgeCode_stage (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (R : OmegaNestedRationalEdgeCode D) :
    OmegaNestedRationalStageCode a D where
  potential := omegaNestedRationalEdgePotential a D R
  bounded := omegaNestedRationalEdgePotential_bounded a D R
  approx := by
    intro n F hF
    let W := fun v => (omegaNestedRealEdgeStage a D n).potential v +
      -(omegaPinnedRationalPotential a (omegaNestedRationalEdgePotential a D R n)
        (omegaNestedRationalEdgePotential_bounded a D R n)).potential v
    change omegaRealEnergyOn W F ≤ _
    have hd : ∀ e, omegaRealEdgeDrop W e =
        omegaRealEdgeDrop (omegaNestedRealEdgeStage a D n).potential e +
          -TreeR.ofQ (omegaEdgeDrop TreeN.zero (omegaNestedRationalEdgePotential a D R n) e) := by
      intro e
      unfold W
      rw [omegaRealEdgeDrop_sub, omegaNestedRationalEdgePotential_pinned_drop]
    have hs : ∀ e, ¬ InL e (D.cut n) → omegaRealEdgeDrop W e = 𝟘 := by
      intro e he
      rw [hd, omegaNestedRealEdgeStage_outside a D n e he]
      unfold omegaNestedRationalEdgePotential
      rw [omegaFiniteEdgeIntegral_drop_outside a (D.cut n) (R.coeff n) e he,
        TreeR.ofQ_zero, neg_zero, add_zero]
    have hcut : omegaRealEnergyOn W (D.cut n) = SComplex.sumRL (D.cut n) (fun e =>
        (D.value e + -TreeR.ofQ (R.coeff n e)) * (D.value e + -TreeR.ofQ (R.coeff n e))) := by
      unfold omegaRealEnergyOn
      apply SComplex.sumRL_congr
      intro e he
      unfold omegaRealEdgeCost
      have h := hd e
      rw [omegaNestedRealEdgeStage_on a D n e he] at h
      unfold omegaNestedRationalEdgePotential at h
      rw [omegaFiniteEdgeIntegral_drop_inside a (D.cut n) (D.nodup n) (R.coeff n) e he] at h
      rw [h]
    apply TreeR.le_trans (omegaRealEnergyOn_le_support W (D.cut n) F (D.nodup n) hF hs)
    rw [hcut]
    exact R.error n

theorem omegaNestedRationalEdgeCode_lift (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) (C : OmegaNestedRealTailCertificate D)
    (R : OmegaNestedRationalEdgeCode D) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      omegaTrackedEnergyQuotientLimit a x = omegaNestedRealIntegratedLimit a D C :=
  omegaNestedRationalStageCode_tracked_lift a D C (omegaNestedRationalEdgeCode_stage a D R)

end Rootless
end LocalStar
