import BinaryDigits

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary
namespace CNNA.PaperEExact

local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "S" => r162SqrtSevenReal

abbrev Signed := Bits × Bits
def val (z : Signed) : Q := num z.1 + -(num z.2)
def inc (x y : Signed) : Signed := (plus x.1 y.1,plus x.2 y.2)
def opp (x : Signed) : Signed := (x.2,x.1)
def prod (x y : Signed) : Signed :=
  (plus (times x.1 y.1) (times x.2 y.2),plus (times x.1 y.2) (times x.2 y.1))
def ge (x : Signed) := leDigits x.2 x.1
def le (x y : Signed) := ge (inc y (opp x))
def nil : Signed := ([],[])
def unit : Signed := ([true],[])
def two := inc unit unit
def three := inc two unit
def four := inc two two
def seven := inc four three

theorem inc_ok (x y : Signed) : val (inc x y) = val x + val y := by
  simp only [val,inc,plus_ok,neg_add]
  rw [add_add_add_comm]

theorem opp_ok (x : Signed) : val (opp x) = -val x := by
  simp only [val,opp,neg_add,neg_neg]
  rw [add_comm]

theorem prod_ok (x y : Signed) : val (prod x y) = val x * val y := by
  simp only [val,prod,plus_ok,times_ok,neg_add,right_distrib,left_distrib,neg_mul,mul_neg,neg_neg]
  rw [add_add_add_comm (num x.1 * num y.1),add_comm (num x.2 * num y.2)]
  rw [add_add_add_comm]

theorem nil_ok : val nil = 𝟘 := by simp only [val,nil,num,neg_zero,zero_add]
theorem unit_ok : val unit = 𝟙 := by simp only [val,unit,num,bit,neg_zero,zero_add,add_zero]
theorem two_ok : val two = 𝟙 + 𝟙 := by rw [two,inc_ok,unit_ok]
theorem three_ok : val three = (𝟙 + 𝟙) + 𝟙 := by rw [three,inc_ok,two_ok,unit_ok]
theorem four_ok : val four = (𝟙 + 𝟙) + (𝟙 + 𝟙) := by rw [four,inc_ok,two_ok]
theorem seven_ok : val seven = r162SevenQ := by
  rw [seven,inc_ok,four_ok,three_ok,sevenQ_agree]
  unfold LocalStar.CNNA27.sevenQ LocalStar.CNNA27.threeQ LocalStar.FiveSq.fourS
  simp only [add_assoc]

private theorem diff (x y : Q) : x ≤ y ↔ 𝟘 ≤ y + -x := by
  constructor
  · intro h
    have e := TOField.add_le_add_right (-x) h
    rwa [add_neg_cancel] at e
  · intro h
    have e := TOField.add_le_add_right x h
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at e

theorem ge_ok (x : Signed) : ge x = true ↔ 𝟘 ≤ val x := by
  rw [ge,le_digits,val,diff]

theorem le_ok (x y : Signed) : le x y = true ↔ val x ≤ val y := by
  rw [le,ge_ok,inc_ok,opp_ok,← diff]

def nzq (x y : Signed) : Bool :=
  if ge x then
    if ge y then true else le (prod (prod y y) seven) (prod x x)
  else
    if ge y then le (prod x x) (prod (prod y y) seven) else false

private theorem mixed (x y : F) (hx : x ≤ 𝟘) (hy : 𝟘 ≤ y) :
    𝟘 ≤ x+y ↔ x*x ≤ y*y := by
  have t := TreeR.neg_le_neg hx
  rw [neg_zero] at t
  have e : (𝟘 ≤ x+y) ↔ (-x ≤ y) := by
    rw [TreeR.le_def,neg_zero,add_zero,TreeR.le_def,neg_neg,add_comm y x]
  rw [e,← r67C_id7 x]
  constructor
  · intro h
    have h₁ := TreeR.mul_le_mul_of_nonneg_left t h
    rw [mul_comm (-x) y] at h₁
    exact TreeR.le_trans h₁ (TreeR.mul_le_mul_of_nonneg_left hy h)
  · exact r67C_le_of_sq_le _ _ hy

private theorem sq (b : Q) : (ofQ b*S)*(ofQ b*S) = ofQ (b*b*r162SevenQ) := by
  rw [mul_mul_mul_comm,r162SqrtSevenReal_square,ofQ_mul,ofQ_mul]

private theorem lift_pos {a : Q} (h : 𝟘 ≤ a) : 𝟘 ≤ ofQ a := by
  have t := TreeR.ofQ_le_ofQ h
  rwa [ofQ_zero] at t

private theorem lift_neg {a : Q} (h : ¬ 𝟘 ≤ a) : ofQ a < 𝟘 := by
  have t := TreeR.ofQ_lt_ofQ (show a < 𝟘 from h)
  rwa [ofQ_zero] at t

private theorem hot (x y : Q) (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ ofQ x + ofQ y*S := by
  have h := TreeR.add_le_add (lift_pos hx)
    (r84C_mul_nonneg (lift_pos hy) (TreeR.le_of_lt r162SqrtSevenReal_pos))
  rwa [zero_add] at h

private theorem cold {a : Q} (h : ¬ 𝟘 ≤ a) : ofQ a*S < 𝟘 := by
  have t := TreeR.mul_lt_mul_of_pos_left r162SqrtSevenReal_pos (lift_neg h)
  rwa [mul_zero,mul_comm S] at t

theorem nzq_ok (x y : Signed) : nzq x y = true ↔ 𝟘 ≤ eval (val x,val y) := by
  unfold nzq
  change _ ↔ 𝟘 ≤ ofQ (val x) + ofQ (val y)*S
  by_cases a : ge x = true
  · rw [ite_eq_left a]
    by_cases b : ge y = true
    · rw [ite_eq_left b]
      exact ⟨fun _ => hot _ _ ((ge_ok _).mp a) ((ge_ok _).mp b),fun _ => rfl⟩
    rw [ite_eq_right b,le_ok,prod_ok,prod_ok,prod_ok,seven_ok]
    rw [ge_ok] at a b
    rw [add_comm,mixed _ _ (TreeR.le_of_lt (cold b)) (lift_pos a),sq,← ofQ_mul]
    exact ⟨ofQ_le_ofQ,le_of_ofQ_le⟩
  rw [ite_eq_right a]
  rw [ge_ok] at a
  by_cases b : ge y = true
  · rw [ite_eq_left b,le_ok,prod_ok,prod_ok,prod_ok,seven_ok]
    have h := r84C_mul_nonneg (lift_pos ((ge_ok _).mp b)) (TreeR.le_of_lt r162SqrtSevenReal_pos)
    rw [mixed _ _ (TreeR.le_of_lt (lift_neg a)) h,sq,← ofQ_mul]
    exact ⟨ofQ_le_ofQ,le_of_ofQ_le⟩
  rw [ite_eq_right b]
  rw [ge_ok] at b
  have t := TreeR.add_lt_add_right (ofQ (val y)*S) (lift_neg a)
  rw [zero_add] at t
  exact ⟨fun h => (nomatch h),fun h => False.elim (TreeR.not_lt_of_le h (TreeR.lt_trans t (cold b)))⟩

end CNNA.PaperEExact
