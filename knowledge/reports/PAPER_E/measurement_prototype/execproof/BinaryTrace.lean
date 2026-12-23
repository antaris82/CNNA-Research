import BinaryRun

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit
open LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
namespace CNNA.PaperEExact

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o

theorem ideal_middle (i : Bool) (n : TreeN) : Mid ideal i n := by
  have e := contact_interior apparatus.out i true n
  rw [← ideal_mid,← ideal_unit] at e
  refine ⟨midRest ideal i n,?_,TreeR.le_of_lt e.1,e.2⟩
  rw [midRest,add_left_comm,add_neg_cancel,add_zero]

theorem early_bit (i : Bool) (n : TreeN) :
    earlyBit (machine n) i = true ↔ Early ideal i n := by
  have h := machine_valid n
  have d : 𝟘 < val (prod H337 (den (machine n).z)) := by
    rw [prod_ok]
    exact TOField.mul_pos H_pos (den_pos h.1)
  rw [early_iff ideal i n (ideal_middle i n)]
  exact (meet_ok d (partial_ok h i)).2.2

theorem full_bit (p : N) (i : Bool) (n : TreeN) :
    fullBit (machine n) i = true ↔ fires p ideal i n := by
  have h := machine_valid n
  have e := (meet_ok (den_pos h.1) (gross_ok h i)).2.1
  cases n with
  | nil =>
    have hz : (countStep (rest i o) (feed i o)).1 = o := by
      have hw : eval (qadd (rest i o) (feed i o)) = ofQ halfQ := by
        have hr : rest i o = qconst 𝟘 := rfl
        rw [hr,eval_add,eval_const,ofQ_zero,zero_add]
        have h0 : phaseOrbit o = (𝟙,𝟘) := rfl
        cases i <;>
          simp only [feed,weight,counterWeight,ite_true,Bool.false_eq_true,ite_false,h0,
            eval,mul_zero,neg_zero,ofQ_zero,zero_mul,add_zero]
      have hn : ¬ 𝟙 ≤ eval (qadd (rest i o) (feed i o)) := by
        rw [hw]
        have e1 := TreeR.ofQ_lt_ofQ ff_ew_half_facts.2.2
        rw [ofQ_one] at e1
        exact fun hh => TreeR.not_lt_of_le hh e1
      letI := decideGEOne (qadd (rest i o) (feed i o))
      unfold countStep
      rw [ite_eq_right hn]
    change fullBit (machine o) i = true ↔ fires p ideal i o
    exact ⟨fun h0 => (nomatch hz.symm.trans (e.mp h0)),
      fun hf => False.elim ((limit_prototype p o).2.1 i hf)⟩
  | cons d n =>
    cases d
    exact e.trans (((limit_prototype p n).2.2 n (TreeN.le_refl n)).2 i).1.symm

def lateBit (m : Machine) (i : Bool) := fullBit m i && !earlyBit m i
def select (m : Machine) (i e l : Bool) := (e && earlyBit m i) || (l && lateBit m i)

theorem late_bit (p : N) (i : Bool) (n : TreeN) :
    lateBit (machine n) i = true ↔ (fires p ideal i n ∧ ¬Early ideal i n) := by
  rw [lateBit,Bool.and_eq_true,full_bit p,← early_bit]
  rw [Bool.not_eq_true,Bool.not_eq_true']

theorem accept_bit (p : N) (i : Bool) (n : TreeN) (e l : Bool) :
    select (machine n) i e l = true ↔ Accepted p ideal i n e l := by
  rw [select,Accepted,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,early_bit,late_bit p]

theorem early_one (i : Bool) (n : TreeN) :
    earlyBit (machine n) i = true ↔ (Substep.first (feed i) n).1 = TreeN.one := by
  have h := machine_valid n
  have d : 𝟘 < val (prod H337 (den (machine n).z)) := by
    rw [prod_ok]
    exact TOField.mul_pos H_pos (den_pos h.1)
  exact (meet_ok d (partial_ok h i)).2.1

theorem select_bit (i : Bool) (n : TreeN) (e l : Bool) :
    select (machine n) i e l = true ↔ GateLedger.selected (feed i) n e l = true := by
  have c := contact_trace apparatus.node ideal n (limit_prototype apparatus.node n)
    (fun k _ j => ideal_middle j k)
  exact (accept_bit apparatus.node i n e l).trans ((c n (TreeN.le_succ n) i).2 e l)

private theorem mark_one (a b : Quad) :
    GateLedger.mark (countStep a b).1 = true ↔ (countStep a b).1 = TreeN.one := by
  letI := decideGEOne (qadd a b)
  unfold countStep
  by_cases t : 𝟙 ≤ eval (qadd a b)
  · rw [ite_eq_left t]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  rw [ite_eq_right t]
  exact ⟨fun h => (nomatch h),fun h => nomatch h⟩

theorem late_one (i : Bool) (n : TreeN) :
    lateBit (machine n) i = true ↔ (Substep.second (feed i) n).1 = TreeN.one := by
  have e := select_bit i n false true
  simp only [select,GateLedger.selected,Bool.false_and,Bool.true_and,Bool.false_or] at e
  exact e.trans (mark_one _ _)

end CNNA.PaperEExact
