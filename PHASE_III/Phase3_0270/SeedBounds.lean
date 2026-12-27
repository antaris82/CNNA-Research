import Phase3_0270.Calibration

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
open CNNA.PaperEPrototype CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration.SeedBounds

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)
local notation "three" => (s TreeN.two)


local notation "twoQ" => ((𝟙 : QStar)+𝟙)
local notation "fourQ" => (twoQ+twoQ)
local notation "tri" => (twoQ+𝟙)
local notation "nineQ" => (tri*tri)
local notation "fiveQ" => (fourQ+𝟙)
local notation "q" => quarterQ
local notation "h" => halfQ
local notation "rt" => r162SqrtSevenReal


def shift (n : TreeN) := increment false ideal (turn ideal n)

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

private theorem phase₁ : phaseOrbit u = (q*(-tri),q*𝟙) := by
  change (phaseC*𝟙 + -(q*r162SevenQ*𝟘),q*𝟙+phaseC*𝟘) = _
  rw [mul_one,mul_zero,neg_zero,add_zero,mul_zero,add_zero,c_eq,mul_comm (-tri)]

private theorem phase₂ : phaseOrbit TreeN.two = (q*h*𝟙,q*h*(-tri)) := by
  change phaseStep (phaseOrbit u) = _
  rw [phase₁,scale]
  have a : -tri * -tri + -(r162SevenQ * 𝟙) = twoQ :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  have b : -tri + -tri * 𝟙 = twoQ * (-tri) := by rw [mul_one,right_distrib,one_mul]
  have c : q * twoQ = h := by rw [left_distrib,mul_one,quarter_double]
  rw [a,b,mul_assoc q q twoQ,c,← mul_assoc (q*q),mul_assoc q q twoQ,c,mul_one]

private theorem phase₃ : phaseOrbit three = (q*q*nineQ,q*q*fiveQ) := by
  change phaseStep (phaseOrbit TreeN.two) = _
  rw [phase₂,scale]
  have a : -tri * 𝟙 + -(r162SevenQ * -tri) = twoQ * nineQ :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  have b : 𝟙 + -tri * -tri = twoQ * fiveQ :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  have c : h * twoQ = 𝟙 := by rw [left_distrib,mul_one,half_double]
  rw [a,b,mul_right_comm q h q,mul_assoc (q*q) h,mul_assoc (q*q) h,← mul_assoc h,
    ← mul_assoc h,c,one_mul,one_mul]


local notation "rad" => (q*q*q)
local notation "fifteen" => (tri*fiveQ)
local notation "den" => (fourQ*fourQ*fourQ)

theorem shift_prefix (n : TreeN) :
    shift (s n) = ofQ (twoQ*((phaseOrbit n).2*(phaseOrbit (s n)).2))*rt := by
  have he := endpoints false ideal (s n)
  rw [ideal_history,ideal_unit,mul_one] at he
  apply add_left_cancel (a := halfMeasure (s n))
  rw [shift,← he]
  change ofQ (weightPrefix weight (s n)).1 + ofQ (weightPrefix weight (s n)).2 * rt = _
  rw [prefix_second,prefix_first,ofQ_mul,halfR_agree]
  rfl

theorem first : shift u = 𝟘 := by
  rw [show u = s o from rfl,shift_prefix]
  change ofQ (twoQ*(𝟘*(phaseOrbit (s o)).2))*rt = _
  rw [zero_mul,mul_zero,ofQ_zero,zero_mul]

private theorem factor (a b : QStar) :
    twoQ*((q*h*a)*b) = q*a*b := by
  have hd : twoQ*h=𝟙 := by rw [right_distrib,one_mul,half_double]
  rw [← mul_assoc,← mul_assoc,mul_left_comm twoQ q,hd,mul_one]

theorem third :
    shift three = ofQ (-rad*fifteen)*rt := by
  rw [shift_prefix,phase₂,phase₃]
  change ofQ (twoQ*((q*h*(-tri))*(q*q*fiveQ)))*rt = _
  rw [factor,mul_neg,neg_mul,neg_mul,← mul_assoc (q*tri),mul_right_comm q tri,
    ← mul_assoc q q q,mul_assoc rad]

private theorem second :
    shift TreeN.two = ofQ (-(q*q)*tri)*rt := by
  rw [show TreeN.two = s u from rfl,shift_prefix,phase₁,phase₂]
  change ofQ (twoQ*((q*𝟙)*(q*h*(-tri))))*rt = _
  rw [mul_comm (q*𝟙),factor,mul_one,mul_neg,neg_mul,neg_mul,mul_right_comm]

theorem clear_den : rad * den = 𝟙 := by
  have hf : q * fourQ = 𝟙 := by rw [left_distrib,left_distrib,mul_one,quarter_double,half_double]
  have hs : q*q*(fourQ*fourQ) = 𝟙 := by
    rw [← mul_assoc (q*q),mul_assoc q q,hf,mul_one,hf]
  rw [← mul_assoc rad,mul_right_comm (q*q) q,hs,one_mul,hf]

private theorem pair :
    shift TreeN.two + shift three = ofQ (-rad*(nineQ*tri))*rt := by
  have he : -(q*q)*tri = -rad*(fourQ*tri) := by
    have hf : q * fourQ = 𝟙 := by rw [left_distrib,left_distrib,mul_one,quarter_double,half_double]
    rw [← mul_assoc (-rad),neg_mul rad,mul_assoc (q*q) q,hf,mul_one]
  have hz : fourQ*tri + fifteen = nineQ*tri :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  rw [second,third,← right_distrib,← ofQ_add,he,← left_distrib,hz]

private theorem sqrt_low : ofQ (twoQ+h) ≤ rt := by
  have he : 𝟘 ≤ eval (-(twoQ+h),𝟙) :=
    of_decide_eq_true (inst := decideNonneg _) (by decide +kernel)
  change 𝟘 ≤ ofQ (-(twoQ+h)) + ofQ 𝟙 * rt at he
  rw [ofQ_neg,ofQ_one,one_mul] at he
  have hg := TreeR.add_le_add_right (ofQ (twoQ+h)) he
  rwa [zero_add,add_right_comm (-ofQ (twoQ+h)),neg_add_cancel,zero_add] at hg

private theorem sqrt_high : rt ≤ ofQ tri := by
  have he : 𝟘 ≤ eval (tri,-𝟙) :=
    of_decide_eq_true (inst := decideNonneg _) (by decide +kernel)
  change 𝟘 ≤ ofQ tri + ofQ (-𝟙) * rt at he
  rw [ofQ_neg,ofQ_one,neg_mul,one_mul] at he
  have hg := TreeR.add_le_add_right rt he
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at hg

private theorem scale_pos : 𝟘 < ofQ rad := by
  rw [← ofQ_zero]
  exact ofQ_lt_ofQ (TOField.mul_pos (TOField.mul_pos quarter_pos quarter_pos) quarter_pos)

private theorem below (a b : QStar) (ha : 𝟘 ≤ a)
    (hlt : den*b < a*(twoQ+h)) : ofQ (-rad*a)*rt < -ofQ b := by
  have hh := TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ ha) sqrt_low
  rw [← ofQ_mul] at hh
  have he := TreeR.lt_of_lt_of_le (ofQ_lt_ofQ hlt) hh
  have hg := TreeR.mul_lt_mul_of_pos_left scale_pos he
  rw [← ofQ_mul,← mul_assoc rad,clear_den,one_mul,← mul_assoc,← ofQ_mul] at hg
  have hm := TreeR.add_lt_add_right (-ofQ b) hg
  rw [add_neg_cancel] at hm
  have hv := TreeR.add_lt_add_right (-(ofQ (rad*a)*rt)) hm
  rw [zero_add,add_right_comm (ofQ (rad*a)*rt),add_neg_cancel,zero_add] at hv
  rw [neg_mul rad a,ofQ_neg,neg_mul]
  exact hv

theorem pair_lt : shift TreeN.two + shift three < -𝟙 := by
  rw [pair]
  have hh := below (nineQ*tri) 𝟙
    (of_decide_eq_true (inst := TOField.decLE _ _) (by decide +kernel))
    (of_decide_eq_true (inst := TOField.decLT _ _) (by decide +kernel))
  rwa [ofQ_one] at hh

theorem third_lt : shift three < -ofQ h := by
  rw [third]
  exact below fifteen h
    (of_decide_eq_true (inst := TOField.decLE _ _) (by decide +kernel))
    (of_decide_eq_true (inst := TOField.decLT _ _) (by decide +kernel))

end CNNA.PaperECalibration.SeedBounds
