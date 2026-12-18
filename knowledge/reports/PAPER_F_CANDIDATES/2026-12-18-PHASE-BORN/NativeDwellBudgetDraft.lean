import NativeLiveCompetitorDraft
import NativeBlindAccessDraft
import NativeOutletLimitDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102 PolyId
open CNNA.PaperFCutCompetition CNNA.PaperFCollectiveCompetition
open CNNA.PaperFResidualAccess CNNA.PaperFReturnWitness CNNA.PaperFBlindAccess
namespace CNNA.PaperFDwellBudget

local notation "Q" => QStar
local notation "Ch" k => Child (r248Arity k)
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "cn" => (natCast : TreeN → Q)
local notation "E" => omegaHaarCompletion_energy

def ledger (p : N) (k : TreeN) (A : Coeff) : List (Step k) → TreeR Q
  | [] => 𝟘
  | (i,n)::w => E p (radiation p k i A (s n)) + ledger p k (damp k i A (s n)) w

theorem ledger_exact (p : N) (k : TreeN) (A : Coeff) (hA : balanced k A)
    (w : List (Step k)) :
    E p (r249Block p k [] (finish k A w)) + ledger p k A w = E p (r249Block p k [] A) := by
  induction w generalizing A with
  | nil => exact add_zero _
  | cons c w ih =>
    obtain ⟨i,n⟩ := c
    rw [finish,ledger,add_comm (E p (radiation p k i A (s n))),← add_assoc,
      ih _ (damp_balanced k i A hA _),actual_balance p k i A hA]

theorem ledger_bound (p : N) (k : TreeN) (A : Coeff) (hA : balanced k A)
    (w : List (Step k)) : ledger p k A w ≤ E p (r249Block p k [] A) := by
  have hh := TreeR.add_le_add_right (ledger p k A w)
    (omegaHaarCompletion_energy_nonneg p (r249Block p k [] (finish k A w)))
  rw [zero_add,ledger_exact p k A hA] at hh
  exact hh

theorem dwell_exists (k : TreeN) :
    ∃ n : TreeN, r249P k ≤ cn (s n) * cl104BetaSqQ k := by
  let t := cl104BetaSqQ k
  let x := r249P k * inv t
  refine ⟨archBound x,?_⟩
  have ht := cl104_beta_sq_pos k
  have h := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt ht)
    (TOField.le_trans (le_archBound x) (TOField.natCast_le (TreeN.le_succ _)))
  unfold x t at h
  rw [mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos ht),mul_one] at h
  exact h

theorem squared_survival (k n : TreeN) :
    cl104PowQ (cl104AQ k * cl104AQ k) n = decay k n * decay k n := by
  induction n with
  | nil => exact (one_mul (𝟙 : Q)).symm
  | cons c n ih =>
    cases c
    change (cl104AQ k * cl104AQ k)*cl104PowQ (cl104AQ k * cl104AQ k) n =
      (cl104AQ k * decay k n)*(cl104AQ k * decay k n)
    rw [ih,mul_mul_mul_comm (cl104AQ k) (cl104AQ k)]

theorem dwell_tail (k n : TreeN) (hn : r249P k ≤ cn n * cl104BetaSqQ k) :
    decay k n * decay k n < inv (r249P k) := by
  have hb : (𝟘 : Q) ≤ 𝟙 + -cl104BetaSqQ k := by
    rw [cl104_one_sub_betaSq]
    exact LocalStar.mul_self_nonneg _
  have hh := cl104_bernoulli _ (TOField.le_of_lt (cl104_beta_sq_pos k)) hb n
  rw [cl104_one_sub_betaSq,squared_survival] at hh
  have hi : r249P k < 𝟙 + cn n * cl104BetaSqQ k := by
    rw [add_comm]
    exact TOField.lt_of_le_of_lt hn (TOField.lt_add_of_pos_right TOField.zero_lt_one)
  have hd := (decay_interval k n).1
  have h := TOField.lt_of_lt_of_le (TOField.mul_lt_mul_of_pos_left (TOField.mul_pos hd hd) hi) hh
  have hp : (𝟘 : Q) < r249P k := natCast_pos (TreeN.zero_lt_succ _)
  have he := TOField.mul_lt_mul_of_pos_right (TOField.inv_pos hp) h
  rw [mul_assoc (decay k n * decay k n),mul_inv_cancel' (LocalStar.ne_zero_of_pos hp),
    mul_one,one_mul] at he
  exact he

theorem pair_square (k : TreeN) (i j : Ch k) (hi : i ≠ j) (t : Ch k) :
    pair k i j 𝟙 t.idx * pair k i j 𝟙 t.idx =
    FinSum.delta i (𝟙 : Q) t + FinSum.delta j (𝟙 : Q) t := by
  by_cases h : t = i
  · rw [h,pair_left k i j hi,one_mul,FinSum.delta_self,FinSum.delta_ne _ hi,add_zero]
  by_cases z : t = j
  · rw [z,pair_right k i j hi,neg_mul_neg,one_mul,FinSum.delta_self,FinSum.delta_ne _ (Ne.symm hi),zero_add]
  rw [pair_at,FinSum.delta_ne _ h,FinSum.delta_ne _ z,FinSum.delta_ne _ z,zero_add,mul_zero]

theorem pair_energy (p : N) (k : TreeN) (i j : Ch k) (hi : i ≠ j) :
    E p (r249Block p k [] (pair k i j 𝟙)) = ofQ (factor k) + ofQ (factor k) := by
  have hb := pair_balanced k i j 𝟙
  rw [← omegaHaarCompletion_pair_self,actual_qpair p k _ _ hb hb,qpair,
    FinSum.sumC_congr (pair_square k i j hi),FinSum.sumC_add,FinSum.sumC_delta,FinSum.sumC_delta,
    left_distrib,mul_one,ofQ_add]

theorem majority (p : N) (k : TreeN) (i : Ch k) (A : Coeff)
    (hA : balanced k A) (hi : A i.idx * A i.idx = 𝟙)
    (he : E p (r249Block p k [] A) = ofQ (factor k) + ofQ (factor k))
    (n : TreeN) (hn : decay k n * decay k n < inv (r249P k)) :
    ofQ (factor k) < E p (radiation p k i A n) ∧
    ∀ w : List (Step k), ledger p k (damp k i A n) w < ofQ (factor k) := by
  have ht : ofQ (factor k) < E p (radiation p k i A n) := by
    rw [outlet_loss,lost,hi,one_mul,factor]
    exact ofQ_lt_ofQ (TOField.add_lt_add_left 𝟙 (TOField.neg_lt_neg hn))
  refine ⟨ht,?_⟩
  intro w
  have hb := TreeR.add_lt_add_right (E p (r249Block p k [] (damp k i A n))) ht
  rw [add_comm (ofQ (factor k)),add_comm (E p (radiation p k i A n)),actual_balance p k i A hA,he] at hb
  have hh := TreeR.add_lt_add_right (-ofQ (factor k)) hb
  rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
  exact TreeR.lt_of_le_of_lt (ledger_bound p k _ (damp_balanced k i A hA n) w) hh

theorem either_first (p : N) (k : TreeN) (i j : Ch k) (hi : i ≠ j) (n : TreeN)
    (hn : decay k n * decay k n < inv (r249P k)) :
    let A := pair k i j 𝟙
    ∀ c : Ch k, c = i ∨ c = j →
      ofQ (factor k) < E p (radiation p k c A n) ∧
        ∀ w : List (Step k), ledger p k (damp k c A n) w < ofQ (factor k) := by
  intro A c hc
  apply majority p k c A (pair_balanced k i j 𝟙) _ (pair_energy p k i j hi) n hn
  unfold A
  rcases hc with h|h
  · rw [h,pair_left k i j hi,one_mul]
  · rw [h,pair_right k i j hi,neg_mul_neg,one_mul]

theorem finite_dwell (p : N) (k : TreeN) (i j : Ch k) (hi : i ≠ j) :
    let A := pair k i j 𝟙
    ∃ n : TreeN, ∀ c : Ch k, c = i ∨ c = j →
      ofQ (factor k) < E p (radiation p k c A (s n)) ∧
        ∀ w : List (Step k), ledger p k (damp k c A (s n)) w < ofQ (factor k) := by
  obtain ⟨n,hn⟩ := dwell_exists k
  exact ⟨n,either_first p k i j hi (s n) (dwell_tail k _ hn)⟩

theorem positive_other (p : N) (k : TreeN) (i j : Ch k) (hi : i ≠ j) (m n : TreeN) :
    𝟘 < E p (radiation p k j (damp k i (pair k i j 𝟙) (s m)) (s n)) := by
  have hh : damp k i (pair k i j 𝟙) (s m) j.idx ≠ 𝟘 := by
    rw [damp_neighbor k i j (Ne.symm hi),pair_right k i j hi,pair_left k i j hi,mul_one]
    intro he
    have hu := CRing.neg_eq_of_add_eq_zero he
    rw [neg_neg] at hu
    exact TOField.ne_of_lt (coupling_interval k m).2 hu.symm
  rw [outlet_loss,← ofQ_zero]
  exact ofQ_lt_ofQ (lost_positive k j _ hh n)

end CNNA.PaperFDwellBudget
