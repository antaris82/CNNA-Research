import BinaryPort

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
namespace CNNA.PaperEExact

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "s" => TreeN.succ
local notation "u" => TreeN.one

def sixteen := prod four four
def L81 := prod (prod three three) (prod three three)
def H337 := inc L81 (prod sixteen sixteen)

theorem H_pos : 𝟘 < val H337 := by
  have ht : 𝟘 < val three := by
    rw [three,inc_ok,unit_ok]
    exact sum_pos two_pos TOField.zero_lt_one
  have ha := TOField.mul_pos ht ht
  have hb := TOField.mul_pos four_pos four_pos
  simp only [H337,L81,sixteen,prod_ok,inc_ok]
  exact sum_pos (TOField.mul_pos ha ha) (TOField.mul_pos hb hb)

theorem ratio_ok : val H337 * earlyQ = val L81 := by
  simp only [H337,L81,sixteen,prod_ok,inc_ok,three_ok,four_ok]
  exact splitQ_exact.2.1

def meet (k : Signed) (r : Pair) : Pair := if check k r then sub k r else r

private theorem cmp_q {k : Signed} {r : Pair} {a : Quad} (hk : 𝟘 < val k)
    (h : real r = ofQ (val k) * eval a) : check k r = true ↔ 𝟙 ≤ eval a := by
  rw [check_ok,h]
  have hp := TreeR.ofQ_lt_ofQ hk
  rw [ofQ_zero] at hp
  constructor
  · intro hm
    apply TreeR.le_of_not_lt
    intro ht
    have e := TreeR.mul_lt_mul_of_pos_left hp ht
    rw [mul_one] at e
    exact TreeR.not_lt_of_le hm e
  · intro hm
    have e := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hp) hm
    rwa [mul_one] at e

theorem meet_ok {k : Signed} {r : Pair} {a b : Quad} (hk : 𝟘 < val k)
    (h : real r = ofQ (val k) * eval (qadd a b)) :
    real (meet k r) = ofQ (val k) * eval (countStep a b).2 ∧
    (check k r = true ↔ (countStep a b).1 = u) ∧
    (check k r = true ↔ GateLedger.mark (countStep a b).1 = true) := by
  letI := decideGEOne (qadd a b)
  unfold countStep meet
  have e := cmp_q hk h
  by_cases t : 𝟙 ≤ eval (qadd a b)
  · rw [ite_eq_left t,ite_eq_left (e.mpr t)]
    refine ⟨?_,⟨fun _ => rfl,fun _ => e.mpr t⟩,⟨fun _ => rfl,fun _ => e.mpr t⟩⟩
    dsimp only
    rw [sub_ok,h,eval_add (qadd a b),eval_const,ofQ_neg,ofQ_one,left_distrib,mul_neg,mul_one]
  rw [ite_eq_right t,ite_eq_right (mt e.mp t)]
  exact ⟨h,⟨fun h0 => False.elim (t (e.mp h0)),fun h0 => nomatch h0⟩,
    ⟨fun h0 => False.elim (t (e.mp h0)),fun h0 => nomatch h0⟩⟩

/-- State just before one block. The two balances are evaluated separately. -/
structure Machine where
  z : Rotor
  a : Pair
  b : Pair

def start : Machine := ⟨seed,(nil,nil),(nil,nil)⟩
def balance (m : Machine) (i : Bool) : Pair := if i then m.b else m.a
def gross (m : Machine) (i : Bool) := sjoin (balance m i) (input m.z i)
def partialIn (m : Machine) (i : Bool) :=
  sjoin (scale H337 (balance m i)) (scale L81 (input m.z i))
def fullBit (m : Machine) (i : Bool) := check (den m.z) (gross m i)
def earlyBit (m : Machine) (i : Bool) := check (prod H337 (den m.z)) (partialIn m i)
def keep (m : Machine) (i : Bool) := scale sixteen (meet (den m.z) (gross m i))
def advance (m : Machine) : Machine := ⟨turn m.z,keep m false,keep m true⟩
def machine : TreeN → Machine
  | [] => start
  | _::n => advance (machine n)

def rest (i : Bool) (n : TreeN) := (CNNA.PaperFNativeBinary.run 𝟘 (feed i) n).2
def Valid (m : Machine) (n : TreeN) : Prop :=
  Good m.z n ∧ ∀ i, real (balance m i) = ofQ (val (den m.z)) * eval (rest i n)

theorem gross_ok {m : Machine} {n : TreeN} (h : Valid m n) (i : Bool) :
    real (gross m i) = ofQ (val (den m.z)) * eval (qadd (rest i n) (feed i n)) := by
  rw [gross,sjoin_ok,h.2 i,input_ok h.1,eval_add,left_distrib]

theorem partial_ok {m : Machine} {n : TreeN} (h : Valid m n) (i : Bool) :
    real (partialIn m i) = ofQ (val (prod H337 (den m.z))) *
      eval (qadd (rest i n) (portion earlyQ (feed i n))) := by
  rw [partialIn,sjoin_ok,scale_ok,scale_ok,h.2 i,input_ok h.1,prod_ok,ofQ_mul,eval_add,
      portion_eval,left_distrib,mul_assoc (ofQ (val H337)) _ (eval (rest i n)),
      mul_mul_mul_comm (ofQ (val H337)) _ (ofQ earlyQ),← ofQ_mul,ratio_ok]

private theorem den_turn (z : Rotor) :
    val (den (turn z)) = val sixteen * val (den z) := by
  simp only [turn,den,sixteen,prod_ok]
  rw [mul_mul_mul_comm (val four) (val z.h),mul_left_comm]

theorem advance_valid {m : Machine} {n : TreeN} (h : Valid m n) : Valid (advance m) (s n) := by
  refine ⟨turn_good h.1,?_⟩
  intro i
  have e : balance (advance m) i = keep m i := by cases i <;> rfl
  change real (balance (advance m) i) = ofQ (val (den (turn m.z))) *
    eval (countStep (rest i n) (feed i n)).2
  rw [e,keep,scale_ok,(meet_ok (den_pos h.1) (gross_ok h i)).1,den_turn,ofQ_mul,mul_assoc]

theorem machine_valid (n : TreeN) : Valid (machine n) n := by
  induction n with
  | nil =>
    refine ⟨seed_good,?_⟩
    intro i
    have hb : balance (machine []) i = (nil,nil) := by cases i <;> rfl
    have hr : rest i [] = qconst 𝟘 := rfl
    rw [hb,hr,eval_const,ofQ_zero,mul_zero]
    simp only [real,eval,nil_ok,ofQ_zero,zero_mul,zero_add]
  | cons d n ih =>
    cases d
    exact advance_valid ih

end CNNA.PaperEExact
