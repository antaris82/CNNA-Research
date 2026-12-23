import ChannelChoice
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperECalibration CNNA.LocalGate CNNA.PaperELag CNNA.PaperEGrid
namespace CNNA.PaperEChannels

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "Lt" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "cn" => (natCast : TreeN → QStar)
local notation "R" => CNNA.PaperFNativeBinary.run
local notation "Word" => TreeN → Quad
set_option maxHeartbeats 600000

def balance (r t : Quad) := portion halfQ (qadd (qadd (qconst 𝟙) (qneg r)) t)

theorem balance_eval (r t : Quad) :
    eval (balance r t) = ofQ halfQ * (𝟙+ -eval r + eval t) := by
  rw [balance,portion_eval,eval_add,eval_add,eval_const,eval_neg,ofQ_one]

theorem balance_pos {r t : Quad} (hr : eval r < 𝟙) (ht : 𝟘 ≤ eval t) :
    𝟘 < eval (balance r t) := by
  rw [balance_eval]
  have h := TreeR.add_le_add_left (𝟙 + -eval r) ht
  rw [add_zero] at h
  exact TreeR.mul_pos (ofQ_lt_ofQ ff_ew_half_facts.2.1)
    (TreeR.lt_of_lt_of_le (ltgap.mpr hr) h)

theorem balanced_unit (r t : Quad) :
    eval (balance r t) + eval (balance t r) = 𝟙 := by
  rw [balance_eval,balance_eval,← left_distrib,add_assoc 𝟙 (-eval r),add_assoc 𝟙 (-eval t),
    add_add_add_comm 𝟙 (_+_) 𝟙,add_comm (-eval t) (eval r),add_add_add_comm (-eval r),
    neg_add_cancel,add_neg_cancel,add_zero,add_zero,left_distrib,mul_one,← ofQ_add,half_double,ofQ_one]

theorem half_pair (x : F) : ofQ halfQ*x+ofQ halfQ*x = x := by
  rw [← right_distrib,← ofQ_add,half_double,ofQ_one,one_mul]

theorem balanced_inputs (r t : Quad) :
    eval (qadd r (balance r t)) = eval (qadd t (balance t r)) := by
  have e : ∀ x y : F, x+ofQ halfQ*(𝟙+ -x+y) = ofQ halfQ*(𝟙+x+y) := by
    intro x y
    rw [left_distrib,left_distrib,left_distrib,left_distrib,mul_neg,
      ← add_assoc x,add_comm x,add_assoc _ (-(ofQ halfQ*x)) x,
      show -(ofQ halfQ * x) + x = ofQ halfQ*x by
        exact (congrArg (fun z => -(ofQ halfQ*x)+z) (half_pair x).symm).trans
          (by rw [← add_assoc,neg_add_cancel,zero_add])]
  rw [eval_add,eval_add,balance_eval,balance_eval,e,e,add_right_comm]

theorem balanced_failure (r t : Quad) (hr : Band 𝟙 (eval r)) (ht : Band 𝟙 (eval t)) :
    𝟘 < eval (balance r t) ∧ 𝟘 < eval (balance t r) ∧
    eval (balance r t)+eval (balance t r) = 𝟙 ∧
    (((countStep r (balance r t)).1 = o ∧ (countStep t (balance t r)).1 = o) ∨
     ((countStep r (balance r t)).1 = u ∧ (countStep t (balance t r)).1 = u)) := by
  refine ⟨balance_pos hr.2 ht.1,balance_pos ht.2 hr.1,balanced_unit r t,?_⟩
  letI := decideGEOne (qadd r (balance r t))
  letI := decideGEOne (qadd t (balance t r))
  unfold countStep
  by_cases h : 𝟙 ≤ eval (qadd r (balance r t))
  · have g := h
    rw [balanced_inputs] at g
    rw [ite_eq_left h,ite_eq_left g]
    exact Or.inr ⟨rfl,rfl⟩
  · have g := h
    rw [balanced_inputs] at g
    rw [ite_eq_right h,ite_eq_right g]
    exact Or.inl ⟨rfl,rfl⟩

end CNNA.PaperEChannels
