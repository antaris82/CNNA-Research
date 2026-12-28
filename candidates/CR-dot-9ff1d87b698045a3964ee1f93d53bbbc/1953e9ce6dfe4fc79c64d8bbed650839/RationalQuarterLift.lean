import RationalQuarterCrossing
import TreeAnalysis.RealOrderApartness

open CSR CRing TField TreeR
namespace LocalStar.Rootless.RationalQuarterLift
open RationalQuarterCrossing PolyId
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def lift (b : F) (z : Q × Q) : F × F := (ofQ z.1,b*ofQ z.2)
def turn (a : Q) (b : F) (z : F × F) : F × F :=
    (ofQ a*z.1 + -(b*z.2),b*z.1 + ofQ a*z.2)
def realOrbit (a : Q) (b : F) (n : TreeN) : F × F :=
    UnaryPath.iterate (turn a b) n (𝟙,𝟘)

theorem lift_step (a : Q) (b : F) (hb : b*b = ofQ (defect a)) (z : Q × Q) :
    lift b (step a z) = turn a b (lift b z) := by
    change (ofQ (a*z.1 + -(defect a*z.2)),b*ofQ (z.1+a*z.2)) =
        (ofQ a*ofQ z.1 + -(b*(b*ofQ z.2)),b*ofQ z.1 + ofQ a*(b*ofQ z.2))
    rw [ofQ_add,ofQ_mul,ofQ_neg,ofQ_mul,← mul_assoc b b,hb,ofQ_add,ofQ_mul,left_distrib,mul_left_comm b]

theorem lift_orbit (a : Q) (b : F) (hb : b*b = ofQ (defect a)) (n : TreeN) :
    lift b (orbit a n (𝟙,𝟘)) = realOrbit a b n := by
    induction n with
    | nil =>
      change (ofQ (𝟙 : Q),b*ofQ (𝟘 : Q)) = ((𝟙 : F),𝟘)
      rw [ofQ_one,ofQ_zero,mul_zero]
    | cons i n ih =>
      cases i
      change lift b (step a (orbit a n (𝟙,𝟘))) = turn a b (realOrbit a b n)
      rw [lift_step a b hb,ih]

theorem lift_norm (a : Q) (b : F) (hb : b*b = ofQ (defect a)) (z : Q × Q) :
    (lift b z).1*(lift b z).1 + (lift b z).2*(lift b z).2 = ofQ (norm a z) := by
    change ofQ z.1*ofQ z.1 + (b*ofQ z.2)*(b*ofQ z.2) = ofQ (norm a z)
    have he : (b*ofQ z.2)*(b*ofQ z.2) = (b*b)*(ofQ z.2*ofQ z.2) := by
      rw [mul_assoc, mul_left_comm (ofQ z.2), ← mul_assoc b b]
    rw [he,hb,← ofQ_mul,← ofQ_mul,← ofQ_mul,← ofQ_add]
    rfl

theorem endpoint_bound (x y d : F) (hy : 𝟘 ≤ y) (hn : x*x+y*y = 𝟙)
    (hd : x*x ≤ d) (hx : 𝟘 ≤ x*x) : x*x + (y + -𝟙)*(y + -𝟙) ≤ d+d := by
    have hy2 := TreeR.add_le_add_right (y*y) hx
    rw [zero_add,hn] at hy2
    have hy1 : y ≤ 𝟙 := by
      apply TreeR.le_of_not_lt
      intro h
      have hp := TreeR.lt_trans TreeR.zero_lt_one h
      have h' := TreeR.mul_lt_mul_of_pos_left hp h
      rw [mul_one] at h'
      exact TreeR.not_lt_of_le hy2 (TreeR.lt_trans h h')
    have hg : 𝟘 ≤ 𝟙 + -y := by
      have h := TreeR.add_le_add_right (-y) hy1
      rw [add_neg_cancel] at h
      exact h
    have hi := TreeR.add_le_add_left (𝟙 + -y) (TreeR.mul_le_mul_of_nonneg_left hy hg)
    rw [mul_zero] at hi
    have hh : 𝟙 + -y ≤ x*x := by
      have id : (𝟙 + -y) + y*(𝟙 + -y) = 𝟙 + -(y*y) := by
        let Y := PE.var o
        have hcheck : polyCheck ((PE.one + -Y) + Y*(PE.one + -Y)) (PE.one + -(Y*Y)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [y]) hcheck
      have hright : 𝟙 + -(y*y) = x*x := by rw [← hn,add_sub_cancel_right]
      rw [id,hright,add_zero] at hi
      exact hi
    have hj : x*x + (y + -𝟙)*(y + -𝟙) = (𝟙 + -y)+(𝟙 + -y) := by
      let X := PE.var o
      let Y := PE.var TreeN.one
      have hcheck : polyCheck (X*X+(Y + -PE.one)*(Y + -PE.one)) ((X*X+Y*Y)+PE.one + -(Y+Y)) = true := by decide +kernel
      have he : x*x + (y + -𝟙)*(y + -𝟙) = (x*x+y*y)+𝟙 + -(y+y) := polyCheck_sound (ρ := lookup [x,y]) hcheck
      rw [he,hn,neg_add,add_add_add_comm]
    rw [hj]
    exact TreeR.add_le_add (TreeR.le_trans hh hd) (TreeR.le_trans hh hd)

theorem quarter_real (a : Q) (ha : (𝟘 : Q) ≤ a) (hq : a < 𝟙)
    (b : F) (hb : b*b = ofQ (defect a)) (hpos : 𝟘 ≤ b) :
    let z := realOrbit a b (s (quarterIndex a))
    z.1*z.1 + (z.2 + -𝟙)*(z.2 + -𝟙) ≤ ofQ (defect a)+ofQ (defect a) := by
    rw [← lift_orbit a b hb]
    let z := orbit a (s (quarterIndex a)) (𝟙,𝟘)
    have h := quarter_endpoint a ha hq
    apply endpoint_bound
    · have hp := TreeR.ofQ_le_ofQ h.2.1
      rw [ofQ_zero] at hp
      have hc := TreeR.mul_le_mul_of_nonneg_left hpos hp
      rw [mul_zero] at hc
      exact hc
    · rw [lift_norm a b hb,h.2.2.1,ofQ_one]
    · change ofQ z.1*ofQ z.1 ≤ ofQ (defect a)
      rw [← ofQ_mul]
      exact TreeR.ofQ_le_ofQ h.2.2.2
    · change 𝟘 ≤ ofQ z.1*ofQ z.1
      rw [← ofQ_mul,← ofQ_zero]
      have hn := TOField.neg_le_neg h.1
      rw [neg_zero] at hn
      have hh := TOField.mul_nonneg hn hn
      rw [neg_mul_neg] at hh
      exact TreeR.ofQ_le_ofQ hh

end LocalStar.Rootless.RationalQuarterLift
