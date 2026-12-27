import Phase3_0270.PhaseSeparation
import Phase3_0267.SeedLock
import Phase3_0267.ContactMargin

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperETemporal.ElasticPort
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperELimit

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "cn" => (natCast : TreeN → Q)
local notation "S" => r162SqrtSevenReal

def stream (m : TreeN) (i : Bool) (k : TreeN) := feed i (m+k)

theorem translated_pair (m : TreeN) : JointInput (stream m false) (stream m true) :=
  fun k => rotor_input (m+k)

theorem difference (m n : TreeN) (i : Bool) :
    eval (weightPrefix (feed i) m) + eval (weightPrefix (stream m i) n) =
    eval (weightPrefix (feed i) (m+n)) := by
  induction n with
  | nil =>
    change _ + eval (qconst 𝟘) = eval (weightPrefix (feed i) (m+o))
    rw [eval_const,ofQ_zero,add_zero,TreeN.add_zero]
  | cons d n ih =>
    cases d
    change _ + eval (qadd (weightPrefix (stream m i) n) (feed i (m+n))) =
      eval (weightPrefix (feed i) (m+s n))
    rw [TreeN.add_succ,eval_add,← add_assoc,ih,← eval_add]
    rfl

theorem shift_part (k : TreeN) :
    shift k = ofQ (weightPrefix weight (s k)).2*S := by
  unfold shift eval
  rw [prefix_first,ofQ_mul,halfR_agree,add_right_comm,add_neg_cancel,zero_add]

theorem interval_separation (m n : TreeN) (q : Q)
    (h : eval (weightPrefix (stream (s m) false) (s n)) = ofQ q) :
    v (m+s n) = v m := by
  have ht := difference (s m) (s n) false
  rw [h,TreeN.succ_add] at ht
  let a := weightPrefix weight (s m)
  let b := weightPrefix weight (s (m+s n))
  have hz : eval (qadd (qadd a (qconst q)) (qneg b)) = 𝟘 := by
    rw [eval_add,eval_neg,eval_add,eval_const]
    change eval (weightPrefix (feed false) (s m)) + ofQ q + -eval b = 𝟘
    rw [ht]
    exact add_neg_cancel _
  have hs : a.2 + 𝟘 + -b.2 = 𝟘 := (eval_injective_zero _ _ hz).2
  rw [add_zero] at hs
  have he : a.2 = b.2 := add_right_cancel (hs.trans (add_neg_cancel b.2).symm)
  have he' : shift m = shift (m+s n) := by
    rw [shift_part,shift_part]
    exact congrArg (fun x : Q => ofQ x*S) he
  have hl := summed m
  rw [he',summed] at hl
  have hn := congrArg (fun x : F => -x) (add_left_cancel hl)
  rwa [neg_neg,neg_neg] at hn

theorem window_irrational (m n : TreeN) (q : Q) :
    eval (weightPrefix (stream (s m) false) (s n)) ≠ ofQ q := by
  intro h
  have hh := TreeN.eq_zero_of_add_eq_self (v_injective _ _ (interval_separation m n q h))
  cases hh

theorem avoid (m n : TreeN) :
    eval (qadd (run 𝟘 (stream (s m) false) n).2 (stream (s m) false n)) ≠ 𝟙 := by
  intro h
  let w := stream (s m) false
  let k := (run 𝟘 w n).1
  apply window_irrational m n (cn k+𝟙)
  change eval (qadd (weightPrefix w n) (w n)) = _
  have hl := run_ledger 𝟘 w n
  rw [ofQ_zero,zero_add] at hl
  rw [eval_add,← hl,add_assoc,← eval_add,h,ofQ_add,ofQ_one]

private theorem initial_silent (w : TreeN → Quad)
    (h : eval (w o) ≤ 𝟙) (ne : eval (w o) ≠ 𝟙) :
    run 𝟘 w (s o) = (o,qadd (qconst 𝟘) (w o)) := by
  let a := qadd (qconst 𝟘) (w o)
  letI := decideGEOne a
  have hn : ¬ 𝟙 ≤ eval a := by
    unfold a
    rw [eval_add,eval_const,ofQ_zero,zero_add]
    exact fun e => ne (TreeR.le_antisymm h e)
  change (o+(countStep (qconst 𝟘) (w o)).1,(countStep (qconst 𝟘) (w o)).2) = _
  unfold countStep
  rw [ite_eq_right hn]
  rfl

theorem startup_later (m : TreeN) :
    countSum 𝟘 𝟘 (stream (s m) false) (stream (s m) true) (s o) = o ∧
    residueSum 𝟘 𝟘 (stream (s m) false) (stream (s m) true) (s o) = 𝟙 := by
  let u := stream (s m) false
  let t := stream (s m) true
  have hx (q : Q) : eval (u o) ≠ ofQ q := by
    intro he
    apply window_irrational m o q
    change eval (qadd (qconst 𝟘) (u o)) = _
    rw [eval_add,eval_const,ofQ_zero,zero_add,he]
  have hw : eval (u o)+eval (t o) = 𝟙 := translated_pair (s m) o
  have hu : eval (u o) ≠ 𝟙 := by rw [← ofQ_one]; exact hx _
  have ht : eval (t o) ≠ 𝟙 := by
    intro h
    rw [h] at hw
    apply hx 𝟘
    rw [ofQ_zero]
    exact add_right_cancel (hw.trans (zero_add _).symm)
  have hb := weights_bounds apparatus.out (s m+o)
  unfold countSum residueSum
  rw [initial_silent u hb.1.2 hu,initial_silent t hb.2.2 ht]
  refine ⟨rfl,?_⟩
  change eval (qadd (qconst 𝟘) (u o)) + eval (qadd (qconst 𝟘) (t o)) = _
  rw [eval_add,eval_add,eval_const,ofQ_zero,zero_add,zero_add,hw]

theorem warm_balance (m n : TreeN) :
    residueSum 𝟘 𝟘 (stream m false) (stream m true) (s n) = 𝟙 := by
  cases m with
  | nil => exact complementary_after_zero apparatus.out n
  | cons d m =>
    cases d
    induction n with
    | nil => exact (startup_later m).2
    | cons c n ih =>
      cases c
      exact parallel_residue _ _ _ _ ih (translated_pair (s m) (s n)) (avoid m (s n))

theorem warm_selection (m n : TreeN) :
    Exclusive 𝟘 𝟘 (stream m false) (stream m true) (s n) := by
  rw [exclusive_iff 𝟘 𝟘 (translated_pair m),warm_balance,warm_balance]

end CNNA.PaperELimit
