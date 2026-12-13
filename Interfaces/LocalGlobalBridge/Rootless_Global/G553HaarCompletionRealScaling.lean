import Rootless_Global.G550HaarCompletionBilinearEnergy
import Rootless_Global.G0j41PinnedRealEnergyScaling

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarNamedScalarBound (c : CSeq QStar) : QStar :=
  natCast (twoPow (bnd c) + TreeN.one)

theorem omegaHaarNamedScalarBound_nonneg (c : CSeq QStar) : 𝟘 ≤ omegaHaarNamedScalarBound c :=
  natCast_nonneg _

theorem omegaHaarNamedScalarBound_le (c : CSeq QStar) :
    TreeR.mkR c ≤ TreeR.ofQ (omegaHaarNamedScalarBound c) := by
  apply TreeR.le_of_lt
  apply TreeR.rpos_mk (c := addSeq (constSeq (omegaHaarNamedScalarBound c)) (negSeq c))
  refine ⟨TreeN.zero,c.mod TreeN.zero,fun n hn => ?_⟩
  show eps TreeN.zero ≤ omegaHaarNamedScalarBound c + -c.seq n
  rw [omegaHaarNamedScalarBound,eps_zero,natCast_add,natCast_one]
  apply le_sub_iff_add_le
  rw [add_comm]
  exact TOField.add_le_add_right _ (TOField.le_trans (le_abs_self _) (abs_le_bnd c hn))

theorem omegaRealExterior_sum_scale (r : TreeR QStar) (U : OmegaNode TreeN.zero → TreeR QStar)
    (A F : List (OmegaOrientedEdge TreeN.zero)) :
    SComplex.sumRL F (omegaRealPrimitiveExteriorCost (omegaRealScale r U) A) =
      (r*r)*SComplex.sumRL F (omegaRealPrimitiveExteriorCost U A) := by
  rw [← SComplex.sumRL_mul_left]
  apply SComplex.sumRL_congr F
  intro e _
  unfold omegaRealPrimitiveExteriorCost
  cases he : memB e A with
  | true => exact (mul_zero (r*r)).symm
  | false => exact omegaRealEdgeCost_scale r U e

def omegaHaarNamedScaleIndex (c : CSeq QStar) (n : TreeN) : TreeN :=
  omegaCylinderTraceModulus (omegaHaarNamedScalarBound (mulSeq c c)) (TreeN.succ (n+n))

theorem omegaHaarNamedScaleCut_tail (p : OmegaNode TreeN.zero) (c : CSeq QStar)
    (A : OmegaHaarNamedEnergyCauchy p) (n : TreeN) :
    OmegaRealPrimitiveExteriorBound (omegaRealScale (TreeR.mkR c) (omegaHaarNamedEnergyLimit p A).potential)
      (omegaHaarNamedEnergyLimit_cut p A (omegaHaarNamedScaleIndex c n)) (eps (TreeN.succ (n+n))) := by
  let j := omegaHaarNamedScaleIndex c n
  let k := TreeN.succ (n+n)
  let C := omegaHaarNamedScalarBound (mulSeq c c)
  intro F hF
  rw [omegaRealExterior_sum_scale]
  have hb : TreeR.mkR c * TreeR.mkR c ≤ TreeR.ofQ C := by
    rw [TreeR.mul_mk]
    exact omegaHaarNamedScalarBound_le (mulSeq c c)
  have ht := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (TreeR.mkR c))
    (omegaHaarNamedEnergyLimit_cut_tail p A j F hF)
  have he := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)) hb
  rw [mul_comm (TreeR.ofQ (eps j)) (TreeR.mkR c * TreeR.mkR c),
    mul_comm (TreeR.ofQ (eps j)) (TreeR.ofQ C),← TreeR.ofQ_mul] at he
  apply TreeR.le_trans ht (TreeR.le_trans he _)
  apply TreeR.ofQ_le_ofQ
  exact TOField.le_trans (omegaCylinderTraceModulus_bound C (omegaHaarNamedScalarBound_nonneg _) k j (TreeN.le_refl _)) (epsq_le_eps k)

def omegaHaarNamedScaleData (p : OmegaNode TreeN.zero) (c : CSeq QStar) (A : OmegaHaarNamedEnergyCauchy p) :
    OmegaPrimitiveTruncationData p (omegaPinnedRealScale (TreeR.mkR c) (omegaHaarNamedEnergyLimit p A)).potential where
  cuts := fun n => omegaHaarNamedEnergyLimit_cut p A (omegaHaarNamedScaleIndex c n)
  nodup := fun n => omegaHaarNamedEnergyLimit_cut_nodup p A (omegaHaarNamedScaleIndex c n)
  tail := omegaHaarNamedScaleCut_tail p c A
  anchorName := constSeq 𝟘
  anchorValue := by
    change TreeR.ofQ (𝟘 : QStar) = _
    rw [TreeR.ofQ_zero,(omegaPinnedRealScale (TreeR.mkR c) (omegaHaarNamedEnergyLimit p A)).gauge]
  edgeNames := fun _ e => mulSeq c (omegaHaarNamedEnergyLimit_edgeName p A e)
  edgeValues := by
    intro n e _
    rw [← TreeR.mul_mk,omegaHaarNamedEnergyLimit_edgeName_rep]
    exact (omegaRealEdgeDrop_scale (TreeR.mkR c) (omegaHaarNamedEnergyLimit p A).potential e).symm

def omegaHaarNamedScale (p : OmegaNode TreeN.zero) (c : CSeq QStar) (A : OmegaHaarNamedEnergyCauchy p) : OmegaHaarNamedEnergyCauchy p :=
  omegaHaarTruncationNamedSequence p _ (omegaHaarNamedScaleData p c A)

theorem omegaHaarNamedScale_limit (p : OmegaNode TreeN.zero) (c : CSeq QStar) (A : OmegaHaarNamedEnergyCauchy p) :
    omegaHaarNamedEnergyLimit p (omegaHaarNamedScale p c A) = omegaPinnedRealScale (TreeR.mkR c) (omegaHaarNamedEnergyLimit p A) :=
  omegaHaarTruncationNamedSequence_limit p _ (omegaHaarNamedScaleData p c A)

def omegaHaarCompletion_scaleNamed (p : OmegaNode TreeN.zero) (c : CSeq QStar) :
    OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p :=
  Quotient.lift (fun A => omegaHaarNamedEnergy_class p (omegaHaarNamedScale p c A)) (by
    intro A B h
    apply Quotient.sound
    apply (omegaHaarNamedEnergyEquivalent_iff_limit p _ _).mpr
    rw [omegaHaarNamedScale_limit,omegaHaarNamedScale_limit,(omegaHaarNamedEnergyEquivalent_iff_limit p A B).mp h])

theorem omegaHaarCompletion_scaleNamed_pinned (p : OmegaNode TreeN.zero) (c : CSeq QStar) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_scaleNamed p c A) =
      omegaPinnedRealScale (TreeR.mkR c) (omegaHaarNamedEnergyCompletion_pinned p A) := by
  induction A using Quotient.ind with
  | _ X => exact omegaHaarNamedScale_limit p c X

def omegaHaarCompletion_scale (p : OmegaNode TreeN.zero) : TreeR QStar →
    OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p :=
  Quot.lift (omegaHaarCompletion_scaleNamed p) (by
    intro c d h
    funext A
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    rw [omegaHaarCompletion_scaleNamed_pinned,omegaHaarCompletion_scaleNamed_pinned]
    exact congrArg (fun r => omegaPinnedRealScale r (omegaHaarNamedEnergyCompletion_pinned p A)) (TreeR.mkR_sound h))

theorem omegaHaarCompletion_scale_pinned (p : OmegaNode TreeN.zero) (r : TreeR QStar) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_scale p r A) = omegaPinnedRealScale r (omegaHaarNamedEnergyCompletion_pinned p A) := by
  induction r using TreeR.ind_mkR with
  | h c => exact omegaHaarCompletion_scaleNamed_pinned p c A

end Rootless
end LocalStar
