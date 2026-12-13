import Rootless_Global.G0j43TrackedRationalEnergyBridge

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaPinnedRealRebase
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealEnergyCarrier b where
  potential := fun v => A.potential v + -A.potential b
  gauge := CRing.add_neg_cancel _
  finiteEnergy := omegaRealBoundedEnergy_shift
    A.potential (-A.potential b) A.finiteEnergy

theorem omegaPinnedRealRebase_potential
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b v : OmegaNode TreeN.zero) :
    (omegaPinnedRealRebase A b).potential v =
      A.potential v + -A.potential b := rfl

theorem omegaPinnedRealRebase_gauge
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero) :
    (omegaPinnedRealRebase A b).potential b = 𝟘 :=
  (omegaPinnedRealRebase A b).gauge

theorem omegaPinnedRealRebase_edgeDrop
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeDrop (omegaPinnedRealRebase A b).potential e =
      omegaRealEdgeDrop A.potential e := by
  change omegaRealEdgeDrop
    (fun v => A.potential v + -A.potential b) e = _
  exact omegaRealEdgeDrop_shift A.potential (-A.potential b) e

theorem omegaPinnedRealRebase_energyOn
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (omegaPinnedRealRebase A b).potential F =
      omegaRealEnergyOn A.potential F := by
  change omegaRealEnergyOn
    (fun v => A.potential v + -A.potential b) F = _
  exact omegaRealEnergyOn_shift A.potential (-A.potential b) F

theorem omegaPinnedRealRebase_id
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a) :
    omegaPinnedRealRebase A a = A := by
  apply omegaPinnedReal_ext
  intro v
  change A.potential v + -A.potential a = A.potential v
  rw [A.gauge, CRing.neg_zero, CSR.add_zero]

theorem omegaPinnedRealRebase_comp
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b c : OmegaNode TreeN.zero) :
    omegaPinnedRealRebase (omegaPinnedRealRebase A b) c =
      omegaPinnedRealRebase A c := by
  apply omegaPinnedReal_ext
  intro v
  change (A.potential v + -A.potential b) +
    -(A.potential c + -A.potential b) =
    A.potential v + -A.potential c
  exact CRing.sub_sub_sub_cancel (A.potential v)
    (A.potential c) (A.potential b)

theorem omegaPinnedRealRebase_inverse
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero) :
    omegaPinnedRealRebase (omegaPinnedRealRebase A b) a = A := by
  rw [omegaPinnedRealRebase_comp, omegaPinnedRealRebase_id]

theorem omegaPinnedRealRebase_injective
    (a b : OmegaNode TreeN.zero) :
    Function.Injective
      (fun A : OmegaPinnedRealEnergyCarrier a => omegaPinnedRealRebase A b) := by
  intro A B h
  have hBack := congrArg
    (fun X : OmegaPinnedRealEnergyCarrier b => omegaPinnedRealRebase X a) h
  rw [omegaPinnedRealRebase_inverse, omegaPinnedRealRebase_inverse] at hBack
  exact hBack

theorem omegaPinnedRealRebase_surjective
    (a b : OmegaNode TreeN.zero) :
    Function.Surjective
      (fun A : OmegaPinnedRealEnergyCarrier a => omegaPinnedRealRebase A b) := by
  intro B
  exact ⟨omegaPinnedRealRebase B a, omegaPinnedRealRebase_inverse B a⟩

theorem omegaPinnedRealRebase_bijective
    (a b : OmegaNode TreeN.zero) :
    Function.Injective
        (fun A : OmegaPinnedRealEnergyCarrier a => omegaPinnedRealRebase A b) ∧
      Function.Surjective
        (fun A : OmegaPinnedRealEnergyCarrier a => omegaPinnedRealRebase A b) :=
  ⟨omegaPinnedRealRebase_injective a b,
    omegaPinnedRealRebase_surjective a b⟩

theorem omegaPinnedRealRebase_zero
    (a b : OmegaNode TreeN.zero) :
    omegaPinnedRealRebase (omegaPinnedRealZero a) b =
      omegaPinnedRealZero b := by
  apply omegaPinnedReal_ext
  intro v
  change (𝟘 : TreeR QStar) + -𝟘 = 𝟘
  rw [CRing.neg_zero, CSR.add_zero]

theorem omegaPinnedRealRebase_add
    {a : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero) :
    omegaPinnedRealRebase (omegaPinnedRealAdd A B) b =
      omegaPinnedRealAdd (omegaPinnedRealRebase A b)
        (omegaPinnedRealRebase B b) := by
  apply omegaPinnedReal_ext
  intro v
  change (A.potential v + B.potential v) +
    -(A.potential b + B.potential b) =
    (A.potential v + -A.potential b) +
      (B.potential v + -B.potential b)
  exact (LocalStar.sub_add_sub_comm
    (A.potential v) (A.potential b)
    (B.potential v) (B.potential b)).symm

theorem omegaPinnedRealRebase_neg
    {a : OmegaNode TreeN.zero}
    (A : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero) :
    omegaPinnedRealRebase (omegaPinnedRealNeg A) b =
      omegaPinnedRealNeg (omegaPinnedRealRebase A b) := by
  apply omegaPinnedReal_ext
  intro v
  change -A.potential v + -(-A.potential b) =
    -(A.potential v + -A.potential b)
  rw [CRing.neg_add, CRing.neg_neg]

theorem omegaPinnedRealRebase_scale
    {a : OmegaNode TreeN.zero}
    (r : TreeR QStar) (A : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero) :
    omegaPinnedRealRebase (omegaPinnedRealScale r A) b =
      omegaPinnedRealScale r (omegaPinnedRealRebase A b) := by
  apply omegaPinnedReal_ext
  intro v
  change r * A.potential v + -(r * A.potential b) =
    r * (A.potential v + -A.potential b)
  exact (CRing.mul_sub r (A.potential v) (A.potential b)).symm

theorem omegaPinnedRealRebase_difference_energyOn
    {a : OmegaNode TreeN.zero}
    (A B : OmegaPinnedRealEnergyCarrier a)
    (b : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn
        (fun v => (omegaPinnedRealRebase A b).potential v +
          -(omegaPinnedRealRebase B b).potential v) F =
      omegaRealEnergyOn
        (fun v => A.potential v + -B.potential v) F := by
  have hFun :
      (fun v => (omegaPinnedRealRebase A b).potential v +
        -(omegaPinnedRealRebase B b).potential v) =
      (fun v => (A.potential v + -B.potential v) +
        -(A.potential b + -B.potential b)) := by
    funext v
    change (A.potential v + -A.potential b) +
      -(B.potential v + -B.potential b) =
      (A.potential v + -B.potential v) +
        -(A.potential b + -B.potential b)
    calc
      (A.potential v + -A.potential b) +
          -(B.potential v + -B.potential b) =
          (A.potential v + -A.potential b) +
            (-B.potential v + -(-B.potential b)) := by
            rw [CRing.neg_add]
      _ = (A.potential v + -B.potential v) +
          -(A.potential b + -B.potential b) :=
          LocalStar.sub_add_sub_comm
            (A.potential v) (A.potential b)
            (-B.potential v) (-B.potential b)
  rw [hFun]
  exact omegaRealEnergyOn_shift
    (fun v => A.potential v + -B.potential v)
    (-(A.potential b + -B.potential b)) F

theorem omegaPinnedRealRebase_cauchy
    {a : OmegaNode TreeN.zero}
    (V : TreeN → OmegaPinnedRealEnergyCarrier a)
    (μ : TreeN → TreeN)
    (hμ : OmegaPinnedRealEnergyCauchy V μ)
    (b : OmegaNode TreeN.zero) :
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaPinnedRealRebase (V n) b) μ := by
  intro k n m hn hm F hF
  change omegaRealEnergyOn
      (fun v => (omegaPinnedRealRebase (V n) b).potential v +
        -(omegaPinnedRealRebase (V m) b).potential v) F ≤ _
  rw [omegaPinnedRealRebase_difference_energyOn]
  exact hμ k n m hn hm F hF

theorem omegaPinnedRealRebase_trackedStage
    (T : OmegaTrackedRationalEnergyData)
    (a b : OmegaNode TreeN.zero) (n : TreeN) :
    omegaPinnedRealRebase (omegaTrackedRationalStage T a n) b =
      omegaTrackedRationalStage T b n := by
  apply omegaPinnedReal_ext
  intro v
  change (TreeR.ofQ (T.potential n v) +
      -TreeR.ofQ (T.potential n a)) +
      -(TreeR.ofQ (T.potential n b) +
        -TreeR.ofQ (T.potential n a)) =
    TreeR.ofQ (T.potential n v) +
      -TreeR.ofQ (T.potential n b)
  exact CRing.sub_sub_sub_cancel _ _ _

theorem omegaPinnedRealRebase_trackedLimit
    (T : OmegaTrackedRationalEnergyData)
    (a b : OmegaNode TreeN.zero) :
    omegaPinnedRealRebase (omegaTrackedRationalLimit T a) b =
      omegaTrackedRationalLimit T b := by
  apply omegaPinnedReal_ext
  intro v
  change omegaGeneralLimitPotential T.potential T.modulus T.cauchy a v +
      -omegaGeneralLimitPotential T.potential T.modulus T.cauchy a b =
    omegaGeneralLimitPotential T.potential T.modulus T.cauchy b v
  have h0 := omegaGeneralLimitPotential_change_anchor
    T.potential T.modulus T.cauchy a b b
  rw [omegaGeneralLimitPotential_gauge] at h0
  have hNeg :
      -omegaGeneralLimitPotential T.potential T.modulus T.cauchy a b =
      omegaGeneralLimitPotential T.potential T.modulus T.cauchy b a :=
    CRing.neg_eq_of_add_eq_zero h0
  rw [hNeg]
  exact omegaGeneralLimitPotential_change_anchor
    T.potential T.modulus T.cauchy a b v

theorem omegaPinnedRealRebase_trackedStrongEnergy
    (T : OmegaTrackedRationalEnergyData)
    (a b : OmegaNode TreeN.zero)
    (k n : TreeN) (hn : TreeN.PathLE (T.modulus k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn
        (fun v => (omegaPinnedRealRebase
            (omegaTrackedRationalLimit T a) b).potential v +
          -(omegaPinnedRealRebase
            (omegaTrackedRationalStage T a n) b).potential v) F ≤
      TreeR.ofQ (eps (K := QStar) k) := by
  rw [omegaPinnedRealRebase_difference_energyOn]
  exact omegaTrackedRationalLimit_strongEnergy T a k n hn F hF

end Rootless
end LocalStar
