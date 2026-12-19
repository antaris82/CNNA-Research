import Phase3_0212.CL101Spectral
import Phase3_0212.C109Main

/-!
Scalar support and dominance for the proposed CL-176 limit ledger.
This module does not assume or prove convergence of any physical register family.
-/
open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CL177
local notation "F" => TreeR QStar
local notation "StreamB" => (TreeN → Bool)

def prep (p : StreamB) (n : TreeN) : QStar :=
  TOField.eps TreeN.one * TreeR.markovSeq (K := QStar) p n

def parameter (p : StreamB) : F :=
  TreeR.ofQ (TOField.eps TreeN.one) * TreeR.markovReal QStar p

def ledger (p : StreamB) : F × F := (parameter p * parameter p, 𝟙)
def Exclusive (p : StreamB) : Prop := (ledger p).1 = 𝟘 ∧ 𝟘 < (ledger p).2
def Dual (p : StreamB) : Prop := 𝟘 < (ledger p).1 ∧ 𝟘 < (ledger p).2

theorem twice_parameter (p : StreamB) :
    parameter p + parameter p = TreeR.markovReal QStar p := by
  have hh : TreeR.ofQ (TOField.eps TreeN.one : QStar) +
      TreeR.ofQ (TOField.eps TreeN.one : QStar) = 𝟙 := by
    rw [← ofQ_add, ← ofQ_one]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)
  unfold parameter
  rw [← right_distrib, hh, one_mul]

theorem left_zero (p : StreamB) : (ledger p).1 = 𝟘 ↔ ∀ i, p i = false := by
  change parameter p * parameter p = 𝟘 ↔ _
  rw [← c101_zero_iff, ← twice_parameter]
  constructor
  · intro h
    have hz : parameter p = 𝟘 :=
      TreeR.eq_of_not_not_eq (fun hn => TreeR.mul_ne_zero' hn hn h)
    rw [hz, zero_add]
  · intro h
    rw [twice_parameter] at h
    unfold parameter
    rw [h, mul_zero, mul_zero]

theorem left_positive (p : StreamB) : 𝟘 < (ledger p).1 ↔ ∃ i, p i = true := by
  change 𝟘 < parameter p * parameter p ↔ _
  constructor
  · intro h
    have ha : TreeR.RApart (parameter p) 𝟘 := TreeR.apart_of_apart_mul_left (Or.inr h)
    unfold parameter at ha
    exact TreeR.exists_true_of_markovReal_apart (TreeR.apart_of_apart_mul_right ha)
  · intro h
    have ht : 𝟘 < parameter p :=
      TreeR.mul_pos (TreeR.zero_lt_ofQ_eps TreeN.one) ((c101_positive_iff p).mpr h)
    exact TreeR.mul_pos ht ht

theorem exclusive_iff (p : StreamB) : Exclusive p ↔ ∀ i, p i = false :=
  ⟨fun h => (left_zero p).mp h.1, fun h => ⟨(left_zero p).mpr h, TreeR.zero_lt_one⟩⟩

theorem dual_iff (p : StreamB) : Dual p ↔ ∃ i, p i = true :=
  ⟨fun h => (left_positive p).mp h.1, fun h => ⟨(left_positive p).mpr h, TreeR.zero_lt_one⟩⟩

theorem support_lpo : (∀ p, Exclusive p ∨ Dual p) ↔ TreeR.LPO := by
  constructor
  · intro h p
    exact (h p).elim (fun z => Or.inr ((exclusive_iff p).mp z))
      (fun a => Or.inl ((dual_iff p).mp a))
  · intro h p
    exact (h p).elim (fun a => Or.inr ((dual_iff p).mpr a))
      (fun z => Or.inl ((exclusive_iff p).mpr z))

theorem support_wlpo : (∀ p, Exclusive p ∨ ¬ Exclusive p) ↔ TreeR.WLPO := by
  simp only [exclusive_iff, TreeR.WLPO]

theorem support_markov : (∀ p, ¬ Exclusive p → Dual p) ↔ TreeR.MarkovPrinciple := by
  constructor
  · intro h p hnn
    apply (dual_iff p).mp
    apply h p
    intro hz
    apply hnn
    rintro ⟨i,hi⟩
    rw [(exclusive_iff p).mp hz i] at hi
    exact nomatch hi
  · intro h p hn
    apply (dual_iff p).mpr
    apply h p
    intro hf
    exact hn ((exclusive_iff p).mpr (fun i => TreeR.bool_false_of_ne_true (fun hi => hf ⟨i,hi⟩)))

/-- Four times the left weight is bounded by the right weight, without division. -/
theorem right_margin (p : StreamB) :
    let l := (ledger p).1
    (l+l)+(l+l) ≤ (ledger p).2 := by
  have hm := c101_markov_unit p
  have h := c109_sq_le_sq hm.1 hm.2
  rw [mul_one, ← twice_parameter p, right_distrib, left_distrib] at h
  exact h

theorem delayed_collision (k : TreeN) :
    ∃ p q, (∀ i, TreeN.PathLE i k → prep p i = prep q i) ∧ Exclusive p ∧ Dual q := by
  refine ⟨fun _ => false, ffLogicSingleHit (TreeN.succ k), ?_,
    (exclusive_iff _).mpr (fun _ => rfl), (dual_iff _).mpr ⟨TreeN.succ k, ?_⟩⟩
  · intro i hi
    unfold prep
    rw [(c101_delayed_positive k).1 i hi]
    rfl
  · unfold ffLogicSingleHit
    exact decide_eq_true rfl

theorem no_prefix_decoder (k : TreeN) (read : (TreeN → QStar) → Bool)
    (hpref : ∀ a b, (∀ i, TreeN.PathLE i k → a i = b i) → read a = read b)
    (correct : ∀ p, read (prep p) = true ↔ Dual p) : False := by
  obtain ⟨p,q,hpq,hp,hq⟩ := delayed_collision k
  have hd := (correct p).mp ((hpref _ _ hpq).trans ((correct q).mpr hq))
  have hl := hd.1
  rw [hp.1] at hl
  exact TreeR.lt_irrefl _ hl

end LocalStar.Rootless.CL177
