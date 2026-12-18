import NativeCutCompetitionDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102 PolyId
open CNNA.PaperFCutCompetition
namespace CNNA.PaperFCollectiveCompetition

local notation "Q" => QStar
local notation "Ch" k => Child (r248Arity k)
local notation "E" => omegaHaarCompletion_energy
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero

def others (k : TreeN) (j : Ch k) (A : Coeff) : Q :=
  FinSum.sumC (r248Arity k) (fun i => A i.idx * A i.idx) + -(A j.idx * A j.idx)

theorem arity_factor (k : TreeN) : r249P k * factor k = r249M k := by
  have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (s k)
  rw [mul_comm,factor,right_distrib,one_mul,neg_mul,inv_mul_cancel' hp,r249_p_minus_one]

theorem collective_split (k : TreeN) (j : Ch k) (A : Coeff) (hA : balanced k A) :
    r249M k * others k j A =
      r249P k * qpair k (remove k j A) (remove k j A) + A j.idx * A j.idx := by
  rw [others,left_distrib,mul_neg,← arity_factor k, mul_assoc (r249P k) (factor k)]
  change r249P k * qpair k A A + -(r249P k * factor k * (A j.idx * A j.idx)) = _
  rw [energy_splitQ k j A hA,left_distrib,arity_factor,← r249_p_minus_one k,add_assoc]
  let x := PE.var o
  let y := PE.var (s o)
  exact congrArg (fun z => r249P k * qpair k (remove k j A) (remove k j A) + z)
    (polyCheck_sound (lookup [r249P k,A j.idx * A j.idx]) (show polyCheck
      (x*y + -((x + -PE.one)*y)) y = true from by decide +kernel))

def lost (k : TreeN) (j : Ch k) (A : Coeff) (n : TreeN) : Q :=
  (A j.idx * A j.idx) * (𝟙 + -(decay k n * decay k n))

theorem collective_balance (k : TreeN) (j : Ch k) (A : Coeff) (hA : balanced k A) (n : TreeN) :
    r249M k * others k j (damp k j A n) + lost k j A n =
      r249M k * others k j A := by
  rw [collective_split k j _ (damp_balanced k j A hA n),collective_split k j A hA,
    damp_residual,damp_selected,add_assoc,lost,mul_mul_mul_comm (decay k n) (A j.idx),
    mul_comm (decay k n * decay k n),left_distrib,mul_one,mul_neg,
    add_comm (A j.idx * A j.idx),← add_assoc (A j.idx * A j.idx * (decay k n * decay k n)),add_neg_cancel,zero_add]

theorem outlet_loss (p : N) (k : TreeN) (j : Ch k) (A : Coeff) (n : TreeN) :
    E p (radiation p k j A n) = ofQ (lost k j A n) := by
  rw [radiation,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,
    cl104_tail_energy p cl104WitnessSite cl104WitnessChild cl104_witness_separate.1
      cl104_witness_separate.2,← decay_represented,lost,ofQ_mul,ofQ_mul,ofQ_add,
      ofQ_one,ofQ_neg,ofQ_mul]

theorem collective_outlet (p : N) (k : TreeN) (j : Ch k) (A : Coeff)
    (hA : balanced k A) (n : TreeN) :
    ofQ (r249M k * others k j (damp k j A n)) + E p (radiation p k j A n) =
      ofQ (r249M k * others k j A) := by
  rw [outlet_loss,← ofQ_add,collective_balance k j A hA]

theorem lost_positive (k : TreeN) (j : Ch k) (A : Coeff) (hj : A j.idx ≠ 𝟘) (n : TreeN) :
    𝟘 < lost k j A (s n) := by
  obtain ⟨ha,hb⟩ := amplitude_interval k
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt ha) (decay_interval k n).2
  rw [mul_one] at hh
  have hl : decay k (s n) < 𝟙 := TOField.lt_of_le_of_lt hh hb
  have hm := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (decay_interval k (s n)).1)
    (TOField.le_of_lt hl)
  rw [mul_one] at hm
  have hp := TOField.add_lt_add_right (-(decay k (s n) * decay k (s n)))
    (TOField.lt_of_le_of_lt hm hl)
  rw [add_neg_cancel] at hp
  exact TOField.mul_pos (LocalStar.mul_self_pos hj) hp

theorem collective_suppression (k : TreeN) (j : Ch k) (A : Coeff)
    (hA : balanced k A) (hj : A j.idx ≠ 𝟘) (n : TreeN) :
    others k j (damp k j A (s n)) < others k j A := by
  have ht : r249M k * others k j (damp k j A (s n)) < r249M k * others k j A := by
    rw [← collective_balance k j A hA (s n)]
    exact TOField.lt_add_of_pos_right (lost_positive k j A hj n)
  intro h
  have hp : (𝟘 : Q) < r249M k := natCast_pos (TreeN.zero_lt_succ _)
  exact ht (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hp) h)

theorem strict_every_step (k : TreeN) (j : Ch k) (A : Coeff)
    (hA : balanced k A) (hj : A j.idx ≠ 𝟘) (n : TreeN) :
    others k j (damp k j A (s n)) < others k j (damp k j A n) := by
  have hn : damp k j A n j.idx ≠ 𝟘 := by
    rw [damp_selected]
    exact TField.mul_ne_zero' (Ne.symm (TOField.ne_of_lt (decay_interval k n).1)) hj
  have hs := collective_suppression k j _ (damp_balanced k j A hA n) hn o
  rw [damp_add] at hs
  exact hs

end CNNA.PaperFCollectiveCompetition
