import Rootless_Global.G564HaarReversibleResponseStep

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarScalar_parallelogram (x y z w : TreeR QStar) :
    ((x + -y) + -(z + -w)) + ((x+y)+(z+w)) = (x+x)+(w+w) := by
  rw [neg_add,neg_neg,add_add_add_comm (x + -y) (-z+w) (x+y) (z+w),
    add_add_add_comm x (-y) x y,add_add_add_comm (-z) w z w,
    neg_add_cancel,add_zero,neg_add_cancel,zero_add]

theorem omegaHaarCompletion_parallelogram (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p A B) +
      omegaHaarCompletion_energy p (omegaHaarCompletion_add p A B) =
      (omegaHaarCompletion_energy p A + omegaHaarCompletion_energy p A) +
      (omegaHaarCompletion_energy p B + omegaHaarCompletion_energy p B) := by
  rw [← omegaHaarCompletion_pair_self p (omegaHaarCompletion_difference p A B),
    ← omegaHaarCompletion_pair_self p (omegaHaarCompletion_add p A B),
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right p A A B,
    omegaHaarCompletion_pair_difference_right p B A B,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right p A A B,omegaHaarCompletion_pair_add_right p B A B,
    ← omegaHaarCompletion_pair_self p A,← omegaHaarCompletion_pair_self p B]
  exact omegaHaarScalar_parallelogram _ _ _ _

theorem omegaHaarCompletion_responseStep_difference_energy_le (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p (omegaHaarCompletion_responseStep p a d A)
      (omegaHaarCompletion_responseStep p d a A)) ≤ (omegaRealTwo*omegaRealTwo)*omegaHaarCompletion_energy p A := by
  let U := omegaHaarCompletion_responseStep p a d A
  let V := omegaHaarCompletion_responseStep p d a A
  have h := omegaHaarCompletion_parallelogram p U V
  change omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U V) +
    omegaHaarCompletion_energy p (omegaHaarCompletion_add p U V) = _ at h
  dsimp only [U,V] at h
  rw [omegaHaarCompletion_responseStep_energy p a d A,omegaHaarCompletion_responseStep_energy p d a A] at h
  have h4 : (omegaRealTwo*omegaRealTwo)*omegaHaarCompletion_energy p A =
      (omegaHaarCompletion_energy p A + omegaHaarCompletion_energy p A) +
      (omegaHaarCompletion_energy p A + omegaHaarCompletion_energy p A) := by
    rw [mul_assoc,omegaRealTwo_mul_eq_add (omegaRealTwo*omegaHaarCompletion_energy p A),
      omegaRealTwo_mul_eq_add (omegaHaarCompletion_energy p A)]
  rw [← h4] at h
  rw [← h]
  have hb := TreeR.add_le_add_left (omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U V))
    (omegaHaarCompletion_energy_nonneg p (omegaHaarCompletion_add p U V))
  rw [add_zero] at hb
  exact hb

theorem omegaHaarCompletion_commutator_scaled_energy_le (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    (omegaRealTwo*omegaRealTwo)*omegaHaarCompletion_energy p (omegaHaarCompletion_commutator p a d A) ≤
      omegaHaarCompletion_energy p A := by
  have h := omegaHaarCompletion_responseStep_difference_energy_le p a d A
  rw [omegaHaarCompletion_responseStep_antisym,omegaHaarCompletion_energy_scale,
    mul_assoc (omegaRealTwo*omegaRealTwo) (omegaRealTwo*omegaRealTwo),
    mul_assoc omegaRealTwo omegaRealTwo ((omegaRealTwo*omegaRealTwo)*omegaHaarCompletion_energy p (omegaHaarCompletion_commutator p a d A)),
    mul_assoc omegaRealTwo omegaRealTwo (omegaHaarCompletion_energy p A)] at h
  have hp : (𝟘 : TreeR QStar) ≤ TreeR.ofQ omegaHalfQ := TreeR.ofQ_le_ofQ omegaHalfQ_nonneg
  have h1 := TreeR.mul_le_mul_of_nonneg_left hp h
  rw [omegaRealHalf_two_mul,omegaRealHalf_two_mul] at h1
  have h2 := TreeR.mul_le_mul_of_nonneg_left hp h1
  rw [omegaRealHalf_two_mul,omegaRealHalf_two_mul] at h2
  exact h2

end Rootless
end LocalStar
