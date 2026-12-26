import Phase3_0267.CausalSubstep
import Phase3_0267.Realization
import Phase3_0212.GenesisDRPRealCountBridge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperETemporal.Substep
namespace CNNA.PaperELimit

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)
local notation "child" => Child (r248Arity o)

def feed (i : Bool) : TreeN → Quad := if i then counterWeight else weight

def input (i early : Bool) (n : TreeN) : Quad :=
  if early then qadd (weightPrefix (feed i) n) (portion earlyQ (feed i n))
  else weightPrefix (feed i) (s n)

def book (i early : Bool) (n : TreeN) : TreeN × Quad :=
  if early then
    ((run 𝟘 (feed i) n).1 + (first (feed i) n).1, (first (feed i) n).2)
  else run 𝟘 (feed i) (s n)

theorem ledger (i early : Bool) (n : TreeN) :
    ofQ (cn (book i early n).1) + eval (book i early n).2 = eval (input i early n) := by
  cases early
  · have h := run_ledger 𝟘 (feed i) (s n)
    rw [ofQ_zero,zero_add] at h
    exact h
  · let w := feed i
    change ofQ (cn ((run 𝟘 w n).1+(first w n).1))+eval (first w n).2 =
      eval (qadd (weightPrefix w n) (portion earlyQ (w n)))
    unfold first
    rw [natCast_add,ofQ_add,add_assoc,countStep_ledger,← add_assoc,run_ledger,
      ofQ_zero,zero_add,eval_add]

theorem feed_bound (j : child) (i : Bool) (n : TreeN) :
    𝟘 ≤ eval (feed i n) ∧ eval (feed i n) ≤ 𝟙 := by
  cases i
  · exact (weights_bounds j n).1
  · exact (weights_bounds j n).2

theorem early_upper : earlyQ < 𝟙 := by
  have h : earlyQ < earlyQ + lateQ := TOField.lt_add_of_pos_right splitQ_pos.2
  rwa [splitQ] at h

theorem early_rest_bounds (j : child) (i : Bool) (n : TreeN) :
    𝟘 ≤ eval (book i true n).2 ∧ eval (book i true n).2 ≤ 𝟙 := by
  have hr := run_bounds 𝟘 (feed i) ⟨TOField.le_refl _,TOField.le_of_lt TOField.zero_lt_one⟩
    (feed_bound j i) n
  apply countStep_bounds (run 𝟘 (feed i) n).2 (portion earlyQ (feed i n)) hr
  have hp : 𝟘 ≤ ofQ earlyQ := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.le_of_lt splitQ_pos.1)
  have hh : ofQ earlyQ ≤ 𝟙 := by
    rw [← ofQ_one]
    exact ofQ_le_ofQ (TOField.le_of_lt early_upper)
  rw [portion_eval]
  have hw := feed_bound j i n
  have h := TreeR.mul_le_mul_of_nonneg_left hp hw.2
  rw [mul_one] at h
  exact ⟨r84C_mul_nonneg hp hw.1,TreeR.le_trans h hh⟩

theorem prefix_first_channel (i : Bool) (n : TreeN) :
    (weightPrefix (feed i) n).1 = cn n * halfQ := by
  have hf (k : TreeN) : (feed i k).1 = halfQ := by cases i <;> rfl
  induction n with
  | nil =>
    change (𝟘 : Q) = 𝟘*halfQ
    rw [zero_mul]
  | cons d n ih =>
    cases d
    change (weightPrefix (feed i) n).1 + (feed i n).1 = cn (s n) * halfQ
    rw [ih,hf,← TreeN.add_one,natCast_add,natCast_one,right_distrib,one_mul]

private theorem fractional (n m : TreeN) : cn n + earlyQ ≠ cn m := by
  intro he
  rcases TreeN.le_or_lt m n with h|h
  · have hh := TOField.natCast_le (K := Q) h
    rw [← he] at hh
    exact TOField.not_lt_of_le hh (TOField.lt_add_of_pos_right splitQ_pos.1)
  · have hh := TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt h)
    rw [← he,← TreeN.add_one,natCast_add,natCast_one] at hh
    exact TOField.not_lt_of_le hh (TOField.add_lt_add_left _ early_upper)

theorem early_not_integer (i : Bool) (n m : TreeN) :
    eval (input i true n) ≠ ofQ (cn m) := by
  intro h
  let v := input i true n
  have he : eval (v.1 + -cn m,v.2) = 𝟘 := by
    change ofQ (v.1 + -cn m) + ofQ v.2 * r162SqrtSevenReal = _
    rw [ofQ_add,ofQ_neg,add_right_comm]
    change eval (input i true n) + -ofQ (cn m) = _
    rw [h,add_neg_cancel]
  have hu := (eval_injective_zero _ _ he).1
  have ht : v.1 = cn m := by
    have hh := congrArg (fun x : Q => x + cn m) hu
    change v.1 + -cn m + cn m = 𝟘 + cn m at hh
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
  have hf : (feed i n).1 = halfQ := by cases i <;> rfl
  change (weightPrefix (feed i) n).1 + earlyQ*(feed i n).1 = cn m at ht
  rw [prefix_first_channel,hf,← right_distrib] at ht
  apply fractional n (m+m)
  rw [natCast_add,← ht,← left_distrib,half_double,mul_one]

private theorem strict_rest (z : Quad) (hb : 𝟘 ≤ eval z ∧ eval z ≤ 𝟙)
    (h0 : eval z ≠ 𝟘) (h1 : eval z ≠ 𝟙) : 𝟘 < eval z ∧ eval z < 𝟙 := by
  refine ⟨eval_strict_pos _ hb.1 h0,?_⟩
  let v := qadd (qconst 𝟙) (qneg z)
  have he : eval v = 𝟙 + -eval z := by
    unfold v
    rw [eval_add,eval_const,ofQ_one,eval_neg]
  have hv : 𝟘 ≤ eval v := by
    rw [he]
    have hh := TreeR.add_le_add_right (-eval z) hb.2
    rwa [add_neg_cancel] at hh
  have hn : eval v ≠ 𝟘 := by
    intro h
    rw [he] at h
    exact h1 (add_right_cancel (h.trans (add_neg_cancel (eval z)).symm)).symm
  have hh := TreeR.add_lt_add_right (eval z) (eval_strict_pos v hv hn)
  rwa [he,add_assoc,neg_add_cancel,add_zero,zero_add] at hh

theorem contact_interior (j : child) (i early : Bool) (n : TreeN) :
    𝟘 < eval (book i early n).2 ∧ eval (book i early n).2 < 𝟙 := by
  cases early
  · cases i
    · exact interior j n
    · have h := TreeR.add_lt_add_right (eval (run 𝟘 counterWeight (s n)).2) (interior j n).2
      unfold residue at h
      rw [complementary_after_zero j n,add_comm 𝟙] at h
      have hh := TreeR.add_lt_add_right (-(𝟙 : F)) h
      rw [add_neg_cancel,add_assoc,add_neg_cancel,add_zero] at hh
      exact ⟨hh,(two_interiors j (s n)).2⟩
  · have h := ledger i true n
    apply strict_rest _ (early_rest_bounds j i n)
    · intro he
      rw [he,add_zero] at h
      exact early_not_integer i n _ h.symm
    · intro he
      rw [he,← ofQ_one,← ofQ_add,← natCast_one,← natCast_add] at h
      exact early_not_integer i n _ h.symm

end CNNA.PaperELimit
