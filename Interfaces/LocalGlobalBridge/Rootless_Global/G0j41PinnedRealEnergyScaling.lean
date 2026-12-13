import Rootless_Global.G0j40PinnedRealEnergyAlgebra

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaRealScale (r : TreeR QStar)
    (V : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaNode TreeN.zero → TreeR QStar :=
  fun v => r * V v

theorem omegaRealEdgeDrop_scale
    (r : TreeR QStar)
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaRealScale r V) e =
      r * omegaRealEdgeDrop V e := by
  unfold omegaRealEdgeDrop omegaRealScale
  exact (CRing.mul_sub r (V e.1)
    (V (omegaStep TreeN.zero e.1 e.2))).symm

theorem omegaRealEdgeCost_scale
    (r : TreeR QStar)
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (omegaRealScale r V) e =
      (r * r) * omegaRealEdgeCost V e := by
  unfold omegaRealEdgeCost
  rw [omegaRealEdgeDrop_scale]
  exact CSR.mul_mul_mul_comm r (omegaRealEdgeDrop V e)
    r (omegaRealEdgeDrop V e)

theorem omegaRealEnergyOn_scale
    (r : TreeR QStar)
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaRealScale r V) F =
      (r * r) * omegaRealEnergyOn V F := by
  induction F with
  | nil =>
      change (𝟘 : TreeR QStar) = (r * r) * 𝟘
      exact (CSR.mul_zero (r * r)).symm
  | cons e es ih =>
      change omegaRealEdgeCost (omegaRealScale r V) e +
          omegaRealEnergyOn (omegaRealScale r V) es =
        (r * r) * (omegaRealEdgeCost V e + omegaRealEnergyOn V es)
      rw [omegaRealEdgeCost_scale, ih, CSR.left_distrib]

theorem omegaRealBoundedEnergy_scale
    (r : TreeR QStar)
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (hV : OmegaRealBoundedEnergy V) :
    OmegaRealBoundedEnergy (omegaRealScale r V) := by
  obtain ⟨M, hM⟩ := hV
  refine ⟨(r * r) * M, ?_⟩
  intro F hF
  rw [omegaRealEnergyOn_scale]
  exact TreeR.mul_le_mul_of_nonneg_left
    (omegaReal_square_nonneg r) (hM F hF)

def omegaPinnedRealScale
    {anchor : OmegaNode TreeN.zero}
    (r : TreeR QStar)
    (A : OmegaPinnedRealEnergyCarrier anchor) :
    OmegaPinnedRealEnergyCarrier anchor where
  potential := omegaRealScale r A.potential
  gauge := by
    change r * A.potential anchor = 𝟘
    rw [A.gauge, CSR.mul_zero]
  finiteEnergy := omegaRealBoundedEnergy_scale r A.potential A.finiteEnergy

theorem omegaPinnedRealScale_potential
    {anchor : OmegaNode TreeN.zero}
    (r : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealScale r A).potential v = r * A.potential v := rfl

theorem omegaPinnedRealScale_energyOn
    {anchor : OmegaNode TreeN.zero}
    (r : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier anchor)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaPinnedRealScale r A).potential F =
      (r * r) * omegaRealEnergyOn A.potential F :=
  omegaRealEnergyOn_scale r A.potential F

theorem omegaPinnedRealScale_one_potential
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealScale (𝟙 : TreeR QStar) A).potential v =
      A.potential v :=
  CSR.one_mul _

theorem omegaPinnedRealScale_zero_potential
    {anchor : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealScale (𝟘 : TreeR QStar) A).potential v = 𝟘 :=
  CSR.zero_mul _

theorem omegaPinnedRealScale_mul_potential
    {anchor : OmegaNode TreeN.zero}
    (r s : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealScale r (omegaPinnedRealScale s A)).potential v =
      (omegaPinnedRealScale (r * s) A).potential v :=
  (CSR.mul_assoc r s (A.potential v)).symm

theorem omegaPinnedRealScale_add_scalar_potential
    {anchor : OmegaNode TreeN.zero}
    (r s : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealScale (r + s) A).potential v =
      (omegaPinnedRealAdd (omegaPinnedRealScale r A)
        (omegaPinnedRealScale s A)).potential v :=
  CSR.right_distrib r s (A.potential v)

theorem omegaPinnedRealScale_add_potential
    {anchor : OmegaNode TreeN.zero}
    (r : TreeR QStar) (A B : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealScale r (omegaPinnedRealAdd A B)).potential v =
      (omegaPinnedRealAdd (omegaPinnedRealScale r A)
        (omegaPinnedRealScale r B)).potential v :=
  CSR.left_distrib r (A.potential v) (B.potential v)

theorem omegaPinnedRealScale_neg_potential
    {anchor : OmegaNode TreeN.zero}
    (r : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier anchor)
    (v : OmegaNode TreeN.zero) :
    (omegaPinnedRealScale (-r) A).potential v =
      (omegaPinnedRealNeg (omegaPinnedRealScale r A)).potential v :=
  CRing.neg_mul r (A.potential v)

theorem omegaRealScale_ofQ
    (r : QStar) (U : OmegaNode TreeN.zero → QStar)
    (v : OmegaNode TreeN.zero) :
    omegaRealScale (TreeR.ofQ r) (fun w => TreeR.ofQ (U w)) v =
      TreeR.ofQ (omegaScale TreeN.zero r U v) :=
  (TreeR.ofQ_mul r (U v)).symm

end Rootless
end LocalStar
