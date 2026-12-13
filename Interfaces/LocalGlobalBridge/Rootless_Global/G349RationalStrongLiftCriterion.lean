import Rootless_Global.G333InfiniteEdgeEnergyIsometry
import Rootless_Global.G314TrackedRepresentativeKernel

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

structure OmegaRationalStrongCode {a : OmegaNode TreeN.zero}
    (V : OmegaPinnedRealEnergyCarrier a) where
  potential : TreeN → OmegaNode TreeN.zero → QStar
  bounded : ∀ n, omegaBoundedEnergy TreeN.zero (potential n)
  approx : ∀ n F, NodupL F →
    omegaRealEnergyOn (fun v => V.potential v +
      -(omegaPinnedRationalPotential a (potential n) (bounded n)).potential v) F ≤
        TreeR.ofQ (eps (K := QStar) n)

theorem omegaRationalPinnedDifference_energy
    (a : OmegaNode TreeN.zero) (U V : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) (hV : omegaBoundedEnergy TreeN.zero V)
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (fun v => (omegaPinnedRationalPotential a U hU).potential v +
      -(omegaPinnedRationalPotential a V hV).potential v) F =
      TreeR.ofQ (omegaEnergyOn TreeN.zero (fun v => U v + -V v) F) := by
  have hf : (fun v => (omegaPinnedRationalPotential a U hU).potential v +
      -(omegaPinnedRationalPotential a V hV).potential v) =
      (fun v => TreeR.ofQ (U v + -V v) + -TreeR.ofQ (U a + -V a)) := by
    funext v
    change (TreeR.ofQ (U v) + -TreeR.ofQ (U a)) +
      -(TreeR.ofQ (V v) + -TreeR.ofQ (V a)) = _
    rw [TreeR.ofQ_add, TreeR.ofQ_neg, TreeR.ofQ_add, TreeR.ofQ_neg,
      neg_add, neg_neg, neg_add, neg_neg, add_add_add_comm]
  rw [hf, omegaRealEnergyOn_shift, omegaRealEnergyOn_ofQ]

theorem omegaRationalStrongCode_cauchy {a : OmegaNode TreeN.zero}
    {V : OmegaPinnedRealEnergyCarrier a} (C : OmegaRationalStrongCode V) :
    OmegaGeneralEnergyCauchy C.potential (fun k => TreeN.succ (TreeN.succ k)) := by
  intro k n m hn hm F hF
  let j := TreeN.succ (TreeN.succ k)
  let P := omegaPinnedRationalPotential a (C.potential n) (C.bounded n)
  let Q := omegaPinnedRationalPotential a (C.potential m) (C.bounded m)
  have heN := C.approx n F hF
  have heM := C.approx m F hF
  have hn' : TreeR.ofQ (eps (K := QStar) n) ≤ TreeR.ofQ (eps (K := QStar) j) :=
    TreeR.ofQ_le_ofQ (eps_le_eps hn)
  have hm' : TreeR.ofQ (eps (K := QStar) m) ≤ TreeR.ofQ (eps (K := QStar) j) :=
    TreeR.ofQ_le_ofQ (eps_le_eps hm)
  have hN := TreeR.le_trans heN hn'
  have hM := TreeR.le_trans heM hm'
  have hPN : omegaRealEnergyOn (fun v => P.potential v + -V.potential v) F =
      omegaRealEnergyOn (fun v => V.potential v + -P.potential v) F := by
    have hf : (fun v => P.potential v + -V.potential v) =
        (fun v => -(V.potential v + -P.potential v)) := by
      funext v
      rw [neg_add, neg_neg, add_comm]
    rw [hf, omegaRealEnergyOn_neg]
  have hPM : omegaRealEnergyOn (fun v => Q.potential v + -V.potential v) F =
      omegaRealEnergyOn (fun v => V.potential v + -Q.potential v) F := by
    have hf : (fun v => Q.potential v + -V.potential v) =
        (fun v => -(V.potential v + -Q.potential v)) := by
      funext v
      rw [neg_add, neg_neg, add_comm]
    rw [hf, omegaRealEnergyOn_neg]
  have ht := omegaRealEnergyOn_difference_triangle P.potential Q.potential V.potential F
  rw [hPN, hPM] at ht
  have hb := TreeR.add_le_add
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hN)
    (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hM)
  have hh := TreeR.le_trans ht hb
  rw [omegaRealFourEps_shift k] at hh
  rw [omegaRationalPinnedDifference_energy] at hh
  exact TreeR.le_of_ofQ_le hh

def omegaRationalStrongCode_tracked {a : OmegaNode TreeN.zero}
    {V : OmegaPinnedRealEnergyCarrier a} (C : OmegaRationalStrongCode V) :
    OmegaTrackedRationalEnergyData where
  potential := C.potential
  modulus := fun k => TreeN.succ (TreeN.succ k)
  cauchy := omegaRationalStrongCode_cauchy C
  bounded := C.bounded

theorem omegaRationalStrongCode_strong {a : OmegaNode TreeN.zero}
    {V : OmegaPinnedRealEnergyCarrier a} (C : OmegaRationalStrongCode V) :
    OmegaPinnedRealStrongConverges
      (omegaTrackedRationalStage (omegaRationalStrongCode_tracked C) a) V := by
  intro k
  refine ⟨k, ?_⟩
  intro n hn F hF
  exact TreeR.le_trans (C.approx n F hF) (TreeR.ofQ_le_ofQ (eps_le_eps hn))

theorem omegaRationalStrongCode_lift {a : OmegaNode TreeN.zero}
    {V : OmegaPinnedRealEnergyCarrier a} (C : OmegaRationalStrongCode V) :
    omegaTrackedRationalLimit (omegaRationalStrongCode_tracked C) a = V := by
  exact (omegaTrackedRationalLimit_unique_strong _ a V (omegaRationalStrongCode_strong C)).symm

def omegaTrackedLimit_strongCode (a : OmegaNode TreeN.zero)
    (T : OmegaTrackedRationalEnergyData) : OmegaRationalStrongCode (omegaTrackedRationalLimit T a) where
  potential := fun k => T.potential (T.modulus k)
  bounded := fun k => T.bounded (T.modulus k)
  approx := by
    intro k F hF
    exact omegaTrackedRationalLimit_strongEnergy T a k (T.modulus k) (TreeN.le_refl _) F hF

theorem omegaTrackedLift_iff_rationalStrongCode (a : OmegaNode TreeN.zero)
    (V : OmegaPinnedRealEnergyCarrier a) :
    (∃ x : OmegaTrackedEnergyQuotient a, omegaTrackedEnergyQuotientLimit a x = V) ↔
      Nonempty (OmegaRationalStrongCode V) := by
  constructor
  · rintro ⟨x, hx⟩
    induction x using Quot.inductionOn with
    | _ T =>
      change omegaTrackedRationalLimit T a = V at hx
      rw [← hx]
      exact ⟨omegaTrackedLimit_strongCode a T⟩
  · rintro ⟨C⟩
    exact ⟨Quot.mk _ (omegaRationalStrongCode_tracked C), omegaRationalStrongCode_lift C⟩

theorem omegaNestedRealIntegratedLimit_tracked_iff_rationalStrongCode
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) :
    (∃ x : OmegaTrackedEnergyQuotient a,
      omegaTrackedEnergyQuotientLimit a x = omegaNestedRealIntegratedLimit a D C) ↔
      Nonempty (OmegaRationalStrongCode (omegaNestedRealIntegratedLimit a D C)) :=
  omegaTrackedLift_iff_rationalStrongCode a _

structure OmegaNestedRationalStageCode (a : OmegaNode TreeN.zero)
    (D : OmegaNestedRealEdgeData) where
  potential : TreeN → OmegaNode TreeN.zero → QStar
  bounded : ∀ n, omegaBoundedEnergy TreeN.zero (potential n)
  approx : ∀ n F, NodupL F →
    omegaRealEnergyOn (fun v => (omegaNestedRealEdgeStage a D n).potential v +
      -(omegaPinnedRationalPotential a (potential n) (bounded n)).potential v) F ≤
        TreeR.ofQ (eps (K := QStar) n)

theorem omegaNestedRealIntegratedLimit_strong_modulus
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) (k n : TreeN)
    (hn : TreeN.PathLE (C.modulus k) n)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    omegaRealEnergyOn (fun v => (omegaNestedRealIntegratedLimit a D C).potential v +
      -(omegaNestedRealEdgeStage a D n).potential v) F ≤
        TreeR.ofQ (eps (K := QStar) k) := by
  apply omegaConverges_le_of_eventual_bound
    (fun m => omegaRealEnergyOn (fun v => (omegaNestedRealEdgeStage a D m).potential v +
      -(omegaNestedRealEdgeStage a D n).potential v) F)
    _ _
    (omegaPinnedRealEdgewiseConverges_stageDifferenceEnergyOn
      (omegaNestedRealEdgeStage a D) (omegaNestedRealIntegratedLimit a D C)
      (omegaPinnedRealStrongConverges_edgewise _ _ (omegaNestedRealIntegratedLimit_strong a D C)) n F)
    (C.modulus k)
  intro m hm
  exact omegaNestedRealStage_energyCauchy a D C k m n hm hn F hF

def omegaNestedRationalStageCode_toStrongCode
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) (R : OmegaNestedRationalStageCode a D) :
    OmegaRationalStrongCode (omegaNestedRealIntegratedLimit a D C) where
  potential := fun k => R.potential (TreeN.maxN
    (C.modulus (TreeN.succ (TreeN.succ k))) (TreeN.succ (TreeN.succ k)))
  bounded := fun k => R.bounded (TreeN.maxN
    (C.modulus (TreeN.succ (TreeN.succ k))) (TreeN.succ (TreeN.succ k)))
  approx := by
    intro k F hF
    let j := TreeN.succ (TreeN.succ k)
    let n := TreeN.maxN (C.modulus j) j
    have hn : TreeN.PathLE (C.modulus j) n := TreeN.le_maxN_left _ _
    have hj : TreeN.PathLE j n := TreeN.le_maxN_right _ _
    let L := omegaNestedRealIntegratedLimit a D C
    let W := omegaNestedRealEdgeStage a D n
    let P := omegaPinnedRationalPotential a (R.potential n) (R.bounded n)
    change omegaRealEnergyOn (fun v => L.potential v + -P.potential v) F ≤ _
    have hL := omegaNestedRealIntegratedLimit_strong_modulus a D C j n hn F hF
    have hP := TreeR.le_trans (R.approx n F hF)
      (TreeR.ofQ_le_ofQ (eps_le_eps hj))
    have hsym : omegaRealEnergyOn (fun v => P.potential v + -W.potential v) F =
        omegaRealEnergyOn (fun v => W.potential v + -P.potential v) F := by
      have hf : (fun v => P.potential v + -W.potential v) =
          (fun v => -(W.potential v + -P.potential v)) := by
        funext v
        rw [neg_add, neg_neg, add_comm]
      rw [hf, omegaRealEnergyOn_neg]
    have ht := omegaRealEnergyOn_difference_triangle L.potential P.potential W.potential F
    rw [hsym] at ht
    have hb := TreeR.add_le_add
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hL)
      (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hP)
    have h := TreeR.le_trans ht hb
    rw [omegaRealFourEps_shift k] at h
    exact h

theorem omegaNestedRationalStageCode_tracked_lift
    (a : OmegaNode TreeN.zero) (D : OmegaNestedRealEdgeData)
    (C : OmegaNestedRealTailCertificate D) (R : OmegaNestedRationalStageCode a D) :
    ∃ x : OmegaTrackedEnergyQuotient a,
      omegaTrackedEnergyQuotientLimit a x = omegaNestedRealIntegratedLimit a D C :=
  (omegaTrackedLift_iff_rationalStrongCode a _).mpr
    ⟨omegaNestedRationalStageCode_toStrongCode a D C R⟩

end Rootless
end LocalStar
