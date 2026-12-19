import NativeCollectiveCompetitionDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102 PolyId
open CNNA.PaperFCutCompetition CNNA.PaperFCollectiveCompetition
namespace CNNA.PaperFResidualAccess

local notation "Q" => QStar
local notation "Ch" k => Child (r248Arity k)
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "E" => omegaHaarCompletion_energy

theorem silent_step (k : TreeN) (i : Ch k) (A : Coeff) (n : TreeN)
    (hi : A i.idx = 𝟘) : damp k i A n = A := by
  funext t
  unfold damp aadd ascale remove
  rw [hi,zero_mul,neg_zero,mul_zero,zero_mul,add_zero,add_zero]

theorem loss_factor_pos (k : TreeN) (i : Ch k) (n : TreeN) :
    (𝟘 : Q) < 𝟙 + -(decay k (s n) * decay k (s n)) := by
  have hh := lost_positive k i (fun _ => 𝟙) LocalStar.one_ne_zero' n
  rw [lost,one_mul,one_mul] at hh
  exact hh

theorem loss_zero_iff (k : TreeN) (i : Ch k) (A : Coeff) (n : TreeN) :
    lost k i A (s n) = 𝟘 ↔ A i.idx = 𝟘 := by
  constructor
  · intro h
    rw [lost,mul_comm] at h
    exact LocalStar.eq_zero_of_mul_self_eq_zero
      (TField.eq_zero_of_mul_eq_zero_left (LocalStar.ne_zero_of_pos (loss_factor_pos k i n)) h)
  · intro h
    rw [lost,h,zero_mul,zero_mul]

theorem actual_zero_iff (p : N) (k : TreeN) (i : Ch k) (A : Coeff) (n : TreeN) :
    E p (radiation p k i A (s n)) = 𝟘 ↔ A i.idx = 𝟘 := by
  rw [outlet_loss,← loss_zero_iff k i A n,← ofQ_zero]
  exact ⟨TreeR.ofQ_injective,congrArg ofQ⟩

theorem residual_read (k : TreeN) (j i : Ch k) (hi : i ≠ j) (A : Coeff) :
    remove k j A i.idx = A i.idx + inv (r249M k) * A j.idx := by
  rw [remove,r249_amp_other k j i hi,mul_neg,neg_neg,mul_comm]

theorem residual_motion (k : TreeN) (j i : Ch k) (hi : i ≠ j) (A : Coeff) (n : TreeN) :
    remove k j A i.idx + -(remove k j (damp k i A n) i.idx) =
      (𝟙 + -decay k n) * (𝟙 + -(inv (r249M k)*inv (r249M k))) * A i.idx := by
  rw [residual_read k j i hi,residual_read k j i hi,damp_selected,
    damp_neighbor k i j (fun e => hi e.symm),coupling]
  let a := PE.var o
  let b := PE.var TreeN.one
  let d := PE.var TreeN.two
  let r := PE.var (s TreeN.two)
  exact polyCheck_sound (lookup [A i.idx,A j.idx,decay k n,inv (r249M k)])
    (show polyCheck ((a+r*b) + -(d*a+r*(b+((PE.one + -d)*r)*a)))
      ((PE.one + -d)*(PE.one + -(r*r))*a) = true from by decide +kernel)

theorem decay_gap (k n : TreeN) : (𝟘 : Q) < 𝟙 + -decay k (s n) := by
  obtain ⟨ha,hb⟩ := amplitude_interval k
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ha) (decay_interval k n).2
  rw [mul_one] at hh
  have hl : decay k (s n) < 𝟙 := TOField.lt_of_le_of_lt hh hb
  have hp := TOField.add_lt_add_right (-decay k (s n)) hl
  rw [add_neg_cancel] at hp
  exact hp

theorem overlap_gap (k : TreeN) :
    (𝟘 : Q) < 𝟙 + -(inv (r249M (s k))*inv (r249M (s k))) := by
  have hm : (𝟙 : Q) < r249M (s k) := by
    change (𝟙 : Q) < natCast (UnitChild.only :: s k)
    rw [natCast_cons]
    exact TOField.lt_add_of_pos_right (natCast_pos (TreeN.zero_lt_succ _))
  have hi := inv_lt_inv (TOField.zero_lt_one : (𝟘 : Q) < 𝟙) hm
  rw [TOField.inv_one] at hi
  have ip := TOField.inv_pos (TOField.lt_trans TOField.zero_lt_one hm)
  have hh := TOField.mul_lt_mul_of_pos_left ip hi
  rw [mul_one] at hh
  have hp := TOField.add_lt_add_right (-(inv (r249M (s k))*inv (r249M (s k))))
    (TOField.lt_trans hh hi)
  rw [add_neg_cancel] at hp
  exact hp

theorem residual_unchanged_iff (p : N) (k : TreeN) (j i : Ch (s k)) (hi : i ≠ j)
    (A : Coeff) (n : TreeN) :
    remove (s k) j (damp (s k) i A (s n)) = remove (s k) j A ↔
      E p (radiation p (s k) i A (s n)) = 𝟘 := by
  rw [actual_zero_iff]
  constructor
  · intro h
    have hh := residual_motion (s k) j i hi A (s n)
    rw [h,add_neg_cancel] at hh
    exact TField.eq_zero_of_mul_eq_zero_left
      (LocalStar.ne_zero_of_pos (TOField.mul_pos (decay_gap (s k) n) (overlap_gap k))) hh.symm
  · intro h
    rw [silent_step (s k) i A _ h]

def motion (k : TreeN) (j i : Ch k) (A : Coeff) (n : TreeN) : Coeff :=
  fun t => remove k j A t + -(remove k j (damp k i A n) t)

theorem motion_shape (k : TreeN) (j i : Ch k) (A : Coeff) (n : TreeN) :
    motion k j i A n =
      ascale ((𝟙 + -decay k n) * A i.idx) (remove k j (r249Amplitude k i)) := by
  funext t
  unfold motion ascale damp aadd remove
  unfold ascale
  let a := PE.var o
  let b := PE.var TreeN.one
  let d := PE.var TreeN.two
  let r := PE.var (s TreeN.two)
  let x := PE.var (s (s TreeN.two))
  let y := PE.var (s (s (s TreeN.two)))
  let z := PE.var (s (s (s (s TreeN.two))))
  exact polyCheck_sound (lookup [A t,A j.idx,A i.idx,decay k n,r249Amplitude k i t,
    r249Amplitude k i j.idx,r249Amplitude k j t]) (show polyCheck
    ((a + -(b*z)) + -(((a + -(d*x)) + r*d*x) + -(((b + -(d*y)) + r*d*y)*z)))
    (((PE.one + -r)*d)*(x + -(y*z))) = true from by decide +kernel)

theorem energy_scaled (k : TreeN) (D : Coeff) (t : Q) :
    qpair k (ascale t D) (ascale t D) = (t*t) * qpair k D D := by
  unfold qpair ascale
  rw [mul_left_comm (t*t) (factor k)]
  apply congrArg (fun q : Q => factor k * q)
  rw [← FinSum.sumC_mul_left]
  apply FinSum.sumC_congr
  intro i
  exact mul_mul_mul_comm t _ t _

theorem residual_norm (k : TreeN) (j i : Ch k) (hi : i ≠ j) :
    qpair k (remove k j (r249Amplitude k i)) (remove k j (r249Amplitude k i)) =
      𝟙 + -(inv (r249M k)*inv (r249M k)) := by
  have h := energy_splitQ k j (r249Amplitude k i) (r249_amp_balanced k i)
  rw [qpair_read k i _ (r249_amp_balanced k i),r249_amp_selected,
    r249_amp_other k i j (fun e => hi e.symm),neg_mul_neg] at h
  rw [h,add_assoc,add_neg_cancel,add_zero]

theorem motion_cost (k : TreeN) (j i : Ch k) (hi : i ≠ j) (A : Coeff) (n : TreeN) :
    (𝟙 + decay k n) * qpair k (motion k j i A n) (motion k j i A n) =
    (𝟙 + -decay k n) * (𝟙 + -(inv (r249M k)*inv (r249M k))) * lost k i A n := by
  rw [motion_shape,energy_scaled,residual_norm k j i hi,lost]
  let a := PE.var o
  let b := PE.var TreeN.one
  let d := PE.var TreeN.two
  exact polyCheck_sound (lookup [A i.idx,decay k n,𝟙 + -(inv (r249M k)*inv (r249M k))])
    (show polyCheck ((PE.one+b)*((((PE.one + -b)*a)*((PE.one + -b)*a))*d))
      ((PE.one + -b)*d*((a*a)*(PE.one + -(b*b)))) = true from by decide +kernel)

theorem motion_balanced (k : TreeN) (j i : Ch k) (A : Coeff) (n : TreeN) :
    balanced k (motion k j i A n) := by
  rw [motion_shape]
  unfold balanced ascale
  have hh := remove_balanced k j _ (r249_amp_balanced k i)
  unfold balanced at hh
  rw [FinSum.sumC_mul_left,hh,mul_zero]

theorem actual_motion_cost (p : N) (k : TreeN) (j i : Ch k) (hi : i ≠ j) (A : Coeff) (n : TreeN) :
    ofQ (𝟙 + decay k n) * E p (r249Block p k [] (motion k j i A n)) =
      ofQ ((𝟙 + -decay k n)*(𝟙 + -(inv (r249M k)*inv (r249M k)))) *
        E p (radiation p k i A n) := by
  have hh := motion_balanced k j i A n
  rw [← omegaHaarCompletion_pair_self,actual_qpair p k _ _ hh hh,outlet_loss,
    ← ofQ_mul,motion_cost k j i hi,ofQ_mul]

end CNNA.PaperFResidualAccess
