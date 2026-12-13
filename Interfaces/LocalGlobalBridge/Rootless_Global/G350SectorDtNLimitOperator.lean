import Rootless_Global.G334FiniteSectorParameterForm
import Rootless_Global.G313SectorFluxPairing

open CSR CRing TField TOField ListOps TreeR FinSum

namespace LocalStar
namespace Rootless

def omegaSectorDtNLimitCoefficient (b : TreeN) : QStar :=
  𝟙 + -inv (omegaNoteArity (TreeN.succ b))

def omegaSectorDtNLimitOperator (b : TreeN)
    (B : OmegaFiniteSectorAmplitude b) : OmegaFiniteSectorAmplitude b :=
  fun c => omegaSectorDtNLimitCoefficient b * B c

theorem omegaSectorDtNLimitOperator_is_rootInflow (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (B : OmegaFiniteSectorAmplitude b)
    (c : Child (TreeN.succ (TreeN.succ b))) :
    omegaSectorDtNLimitOperator b B c =
      omegaSectorRootInflow (TreeN.succ b) z label hl
        (omegaFiniteSectorAmplitudeExtend b B) c := by
  rw [omegaSectorRootInflow_exact]
  unfold omegaFiniteSectorAmplitudeExtend
  rw [dite_eq_left c.lt]
  rfl

theorem omegaSectorDtNLimitOperator_add (b : TreeN)
    (B C : OmegaFiniteSectorAmplitude b) :
    omegaSectorDtNLimitOperator b (fun c => B c + C c) =
      (fun c => omegaSectorDtNLimitOperator b B c + omegaSectorDtNLimitOperator b C c) := by
  funext c
  exact left_distrib _ _ _

theorem omegaSectorDtNLimitOperator_scale (b : TreeN) (r : QStar)
    (B : OmegaFiniteSectorAmplitude b) :
    omegaSectorDtNLimitOperator b (fun c => r * B c) =
      (fun c => r * omegaSectorDtNLimitOperator b B c) := by
  funext c
  change omegaSectorDtNLimitCoefficient b * (r * B c) =
    r * (omegaSectorDtNLimitCoefficient b * B c)
  rw [mul_left_comm]

theorem omegaSectorDtNLimitCoefficient_lower (b : TreeN) :
    eps (K := QStar) TreeN.one ≤ omegaSectorDtNLimitCoefficient b := by
  have h := omegaNoteBranching_inverse_le_half b
  have hneg := TOField.neg_le_neg h
  have hadd := TOField.add_le_add_left (𝟙 : QStar) hneg
  have hh : (𝟙 : QStar) + -eps (K := QStar) TreeN.one = eps (K := QStar) TreeN.one := by
    have hsum := eps_succ_add (K := QStar) TreeN.zero
    rw [eps_zero] at hsum
    rw [← hsum]
    exact CRing.add_sub_cancel_right _ _
  change (𝟙 : QStar) + -eps (K := QStar) TreeN.one ≤
    𝟙 + -inv (omegaNoteArity (TreeN.succ b)) at hadd
  rw [hh] at hadd
  exact hadd

theorem omegaSectorDtNLimitCoefficient_pos (b : TreeN) :
    (𝟘 : QStar) < omegaSectorDtNLimitCoefficient b :=
  TOField.lt_of_lt_of_le (eps_pos (K := QStar) TreeN.one)
    (omegaSectorDtNLimitCoefficient_lower b)

theorem omegaSectorDtNLimitOperator_bijective (b : TreeN) :
    Function.Injective (omegaSectorDtNLimitOperator b) ∧
      Function.Surjective (omegaSectorDtNLimitOperator b) := by
  have hcoef : omegaSectorDtNLimitCoefficient b ≠ 𝟘 :=
    Ne.symm (TOField.ne_of_lt (omegaSectorDtNLimitCoefficient_pos b))
  constructor
  · intro A B h
    funext c
    have hh := congrArg (fun X : OmegaFiniteSectorAmplitude b =>
      inv (omegaSectorDtNLimitCoefficient b) * X c) h
    change inv (omegaSectorDtNLimitCoefficient b) *
      (omegaSectorDtNLimitCoefficient b * A c) =
      inv (omegaSectorDtNLimitCoefficient b) *
        (omegaSectorDtNLimitCoefficient b * B c) at hh
    rw [← mul_assoc, ← mul_assoc, LocalStar.inv_mul_self hcoef, one_mul, one_mul] at hh
    exact hh
  · intro B
    refine ⟨fun c => inv (omegaSectorDtNLimitCoefficient b) * B c, ?_⟩
    funext c
    change omegaSectorDtNLimitCoefficient b *
      (inv (omegaSectorDtNLimitCoefficient b) * B c) = B c
    rw [← mul_assoc, LocalStar.mul_inv_self hcoef, one_mul]

theorem omegaSectorCrossEnergy_operator (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero)
    (A B : OmegaFiniteSectorAmplitude b) :
    omegaBalancedCrossEnergy b z label hl
      (omegaFiniteSectorAmplitudeExtend b A) (omegaFiniteSectorAmplitudeExtend b B) =
      TreeR.ofQ (FinSum.sumC (TreeN.succ (TreeN.succ b))
        (fun c => A c * omegaSectorDtNLimitOperator b B c)) := by
  rw [omegaSectorCrossEnergy_rootFlux]
  apply congrArg TreeR.ofQ
  apply FinSum.sumC_congr
  intro c
  rw [omegaSectorRootInflow_exact]
  unfold omegaFiniteSectorAmplitudeExtend
  rw [dite_eq_left c.lt, dite_eq_left c.lt]
  rfl

theorem omegaSectorDtNForms_operator_converges (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero)
    (A B : OmegaFiniteSectorAmplitude b) :
    TreeR.ConvergesTo (fun n => omegaFiniteSectorDtNForm b z label hl a n A B)
      (TreeR.ofQ (FinSum.sumC (TreeN.succ (TreeN.succ b))
        (fun c => A c * omegaSectorDtNLimitOperator b B c))) := by
  rw [← omegaSectorCrossEnergy_operator b z label hl A B]
  exact omegaFiniteSectorDtNForm_converges b z label hl a A B

theorem omegaSectorDtNForms_basis_converges (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero)
    (i : Child (TreeN.succ (TreeN.succ b))) (B : OmegaFiniteSectorAmplitude b) :
    TreeR.ConvergesTo
      (fun n => omegaFiniteSectorDtNForm b z label hl a n (FinSum.delta i 𝟙) B)
      (TreeR.ofQ (omegaSectorDtNLimitOperator b B i)) := by
  have h := omegaSectorDtNForms_operator_converges b z label hl a (FinSum.delta i 𝟙) B
  have he : FinSum.sumC (TreeN.succ (TreeN.succ b))
      (fun c => FinSum.delta i 𝟙 c * omegaSectorDtNLimitOperator b B c) =
      omegaSectorDtNLimitOperator b B i :=
    LocalStar.sumC_delta_mul i (omegaSectorDtNLimitOperator b B)
  rw [he] at h
  exact h

theorem omegaSectorDtNForms_matrix_entry_converges (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero)
    (i j : Child (TreeN.succ (TreeN.succ b))) :
    TreeR.ConvergesTo
      (fun n => omegaFiniteSectorDtNForm b z label hl a n
        (FinSum.delta i 𝟙) (FinSum.delta j 𝟙))
      (TreeR.ofQ (omegaSectorDtNLimitCoefficient b * FinSum.delta j 𝟙 i)) :=
  omegaSectorDtNForms_basis_converges b z label hl a i (FinSum.delta j 𝟙)

end Rootless
end LocalStar
