import ContactLimit
import TrainBalance

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperELimit
open CNNA.PaperEPrototype CNNA.PaperETemporal
open LocalStar.Rootless.PortBridge
namespace CNNA.RadiativeBridge

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "h" => halfQ
local notation "q" => quarterQ
local notation "tr" => ((𝟙 : Q)+𝟙+𝟙)
set_option maxHeartbeats 350000
set_option maxRecDepth 4096

local notation "twoQ" => ((𝟙 : Q)+𝟙)
local notation "tri" => (twoQ+𝟙)
private theorem c_eq : phaseC = -tri*q := by
  rw [phaseC,threeQuarterQ,neg_mul,right_distrib,right_distrib,one_mul,quarter_double,add_comm h]

private theorem scale (x y t : QStar) :
    phaseStep (t*x,t*y) = (t*q*(-tri*x + -(r162SevenQ*y)),t*q*(x+ -tri*y)) := by
  unfold phaseStep
  dsimp only
  rw [c_eq]
  apply Prod.ext
  · change -tri*q*(t*x) + -(q*r162SevenQ*(t*y)) = _
    rw [mul_left_comm (-tri*q) t,← mul_assoc t (-tri*q),mul_comm (-tri) q,
      ← mul_assoc t q,mul_assoc (t*q),mul_left_comm (q*r162SevenQ) t,
      mul_assoc q,← mul_assoc t q,← mul_neg,← left_distrib]
  · change q*(t*x) + -tri*q*(t*y) = _
    rw [mul_left_comm q t,← mul_assoc,mul_left_comm (-tri*q) t,mul_comm (-tri) q,
      mul_assoc q,← mul_assoc t q,← left_distrib]

theorem phase₁ : phaseOrbit u = (q*(-tri),q*𝟙) := by
  change (phaseC*𝟙 + -(q*r162SevenQ*𝟘),q*𝟙+phaseC*𝟘) = _
  rw [mul_one,mul_zero,neg_zero,add_zero,mul_zero,add_zero,c_eq,mul_comm (-tri)]

theorem phase₂ : phaseOrbit TreeN.two = (q*h*𝟙,q*h*(-tri)) := by
  change phaseStep (phaseOrbit u) = _
  rw [phase₁,scale]
  have a : -tri * -tri + -(r162SevenQ * 𝟙) = twoQ :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  have b : -tri + -tri * 𝟙 = twoQ * (-tri) := by rw [mul_one,right_distrib,one_mul]
  have c : q * twoQ = h := by rw [left_distrib,mul_one,quarter_double]
  rw [a,b,mul_assoc q q twoQ,c,← mul_assoc (q*q),mul_assoc q q twoQ,c,mul_one]


theorem counter_coefficients :
    (counterWeight u).2 = tri*(q*q) ∧
    (counterWeight two).2 = tri*((q*h)*(q*h)) := by
    unfold counterWeight
    rw [phase₁,phase₂]
    dsimp only
    refine ⟨?_,?_⟩
    · rw [mul_one,mul_neg,neg_mul,neg_neg,mul_comm q tri,mul_assoc tri]
    · simp only [mul_one,mul_neg,neg_neg]
      rw [← mul_assoc,mul_comm ((q*h)*(q*h)) tri]

private theorem positive_coeff : (𝟘 : Q) < tri*(q*q) := by
    have ht : (𝟘 : Q) < tri := TOField.lt_trans TOField.zero_lt_one
      (TOField.lt_trans (TOField.lt_add_of_pos_right TOField.zero_lt_one)
      (TOField.lt_add_of_pos_right TOField.zero_lt_one))
    exact TOField.mul_pos ht (TOField.mul_pos quarter_pos quarter_pos)

theorem coefficient_lt : (counterWeight two).2 < (counterWeight u).2 := by
    rw [counter_coefficients.1,counter_coefficients.2,mul_mul_mul_comm,← mul_assoc]
    have h' : (𝟘 : Q) < h := ff_ew_half_facts.2.1
    have h'' : (h : Q) < 𝟙 := ff_ew_half_facts.2.2
    have hd := TOField.mul_lt_mul_of_pos_left h' h''
    rw [mul_one] at hd
    have h₁ := TOField.lt_trans hd h''
    have hh := TOField.mul_lt_mul_of_pos_left positive_coeff h₁
    rwa [mul_one] at hh

theorem counter_distinct : eval (counterWeight u) ≠ eval (counterWeight two) := by
    intro he
    have hzero : eval (qadd (counterWeight u) (qneg (counterWeight two))) = 𝟘 := by
      rw [eval_add,eval_neg,he,add_neg_cancel]
    have hh := (eval_injective_zero _ _ hzero).2
    change (counterWeight u).2 + -(counterWeight two).2 = 𝟘 at hh
    have he := congrArg (fun x : Q => x+(counterWeight two).2) hh
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he
    exact TOField.not_lt_of_le (TOField.le_of_eq he) coefficient_lt

end CNNA.RadiativeBridge
