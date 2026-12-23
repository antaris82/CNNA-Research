import BinaryPort
import Action13Pilot

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEExact CNNA.PaperELagCoding CNNA.PaperESync
namespace CNNA.PaperEAction
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "Lt" => TreeN.PathLT
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

def fourTicks := s (s (s u))
def eightTicks := fourTicks+fourTicks
def twelveTicks := eightTicks+fourTicks
def thirteenTicks := s twelveTicks

def exactTurn : TreeN → Rotor
  | [] => seed
  | _::k => turn (exactTurn k)

def test (k : TreeN) := !ge (opp (prod (exactTurn k).y (exactTurn (s k)).y))

theorem test_four : test fourTicks = true := by decide +kernel
theorem test_eight : test eightTicks = true := by decide +kernel
theorem test_twelve : test twelveTicks = false := by decide +kernel

theorem valid (k : TreeN) : Good (exactTurn k) k := by
  induction k with
  | nil => exact seed_good
  | cons c k ih => cases c; exact turn_good ih

private theorem gt (x : QStar) : ¬ 𝟘 ≤ -x ↔ 𝟘 < x := by
  constructor
  · intro hn
    rcases TOField.lt_or_le 𝟘 x with h|h
    · exact h
    have hh := TOField.neg_le_neg h
    rw [neg_zero] at hh
    exact False.elim (hn hh)
  · intro h
    have hh := TOField.neg_lt_neg h
    rw [neg_zero] at hh
    exact fun e => TOField.not_lt_of_le e hh

theorem test_iff (k : TreeN) : test k = true ↔ cut k = true := by
  have ha := valid k
  have hb := valid (s k)
  rw [test,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,ge_ok,opp_ok,gt,prod_ok,
    ha.2.2,hb.2.2,mul_mul_mul_comm,cut_iff]
  have hp := TOField.mul_pos ha.1 hb.1
  constructor
  · intro hh
    rcases TOField.lt_or_le 𝟘 (ordinate k*ordinate (s k)) with hw|hw
    · exact hw
    have he := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hp) hw
    rw [mul_zero] at he
    exact False.elim (TOField.not_lt_of_le he hh)
  exact TOField.mul_pos hp

theorem four_more {t : TreeN} (ht : cut t = true) :
    prior cut (s (s (s (s t)))) = s (prior cut t) := by
  obtain ⟨a,b,c⟩ := cut_spacing t ht
  rw [prior_succ,c,prior_succ cut (s (s t)),b,prior_succ cut (s t),a,prior_succ cut t,ht]
  rfl

theorem five_more {t : TreeN} (ht : cut t = true) (hc : cut (s (s (s (s t)))) = false) :
    prior cut (s (s (s (s (s t))))) = s (prior cut t) := by
  rw [prior_succ,hc,four_more ht]
  rfl

theorem gaps :
    cut fourTicks = true ∧ cut eightTicks = true ∧ cut thirteenTicks = true ∧
    prior cut eightTicks = s (prior cut fourTicks) ∧ prior cut thirteenTicks = s (prior cut eightTicks) := by
  have ha := (test_iff _).mp test_four
  have hb := (test_iff _).mp test_eight
  have hc : cut twelveTicks = false := Bool.eq_false_iff.mpr (fun e =>
    Bool.false_ne_true (test_twelve.symm.trans ((test_iff _).mpr e)))
  obtain ⟨a,b,c⟩ := cut_spacing eightTicks hb
  refine ⟨ha,hb,cut_return LocalStar.Rootless.PortBridge.apparatus.out eightTicks a b c hc,four_more ha,five_more hb hc⟩

end CNNA.PaperEAction
