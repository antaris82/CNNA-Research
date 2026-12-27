import Phase3_0270.Calibration

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.PaperELimit LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.SingleArm

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "G" => ffDRPRecordGain apparatus u
local notation "H" => c109Half
local notation "Z" => ofQ r162SevenQ
local notation "S" => r162SqrtSevenReal
local notation "O" => ffFoilAdjacentCoord o
local notation "M" => r173RotationMul

def four (x : F) := (x+x)+(x+x)
def eight (x : F) := four x + four x
def weightAt (i : Bool) (q : C) (k : TreeN) := deposit i (turn q k)
def valueAt (i : Bool) (q : C) (k : TreeN) := potentialAt i (turn q k)

private theorem loss (c d x y : F) :
    let a := c*x + -(d*y)
    let e := d*(x*x + -(y*y))
    (c*c+d*d)*(x*x) + -(a*a) =
      d*(e+e+(d*(y*y + -(x*x)) + (c+c)*(x*y))) := by
  let c' := PE.var o
  let d' := PE.var u
  let x' := PE.var TreeN.two
  let y' := PE.var (s TreeN.two)
  let a := c'*x' + -(d'*y')
  let e := d'*(x'*x' + -(y'*y'))
  exact polyCheck_sound (lookup [c,d,x,y]) (show polyCheck
    ((c'*c'+d'*d')*(x'*x') + -(a*a))
    (d'*(e+e+(d'*(y'*y'+ -(x'*x'))+(c'+c')*(x'*y')))) = true from by decide +kernel)

private theorem first_loss (q : C) :
    deposit false q + -deposit false (M O q) = O.2*(H*quadForm (M O q)) := by
  have he : O.1*O.1 + O.2*O.2 = 𝟙 := c109_coord_unit o apparatus.out
  have hl := loss O.1 O.2 q.1 q.2
  dsimp only at hl
  rw [he,one_mul] at hl
  have hf := congrArg (fun z : F => z+quadForm q) (form_difference q)
  rw [add_assoc,neg_add_cancel,add_zero] at hf
  change H*(q.1*q.1) + -(H*((O.1*q.1 + -(O.2*q.2))*(O.1*q.1 + -(O.2*q.2)))) = _
  rw [← mul_neg,← left_distrib,hl,hf,mul_left_comm H O.2]
  rfl

private theorem scale_root (x : F) : Z * (reciprocal*x) = four (O.2*x) := by
  have hd : four O.2 = S := by
    rw [four,binary_second apparatus.out,← right_distrib,← right_distrib,← ofQ_add,
      quarter_double,← ofQ_add,half_double,ofQ_one,one_mul]
  rw [← r162SqrtSevenReal_square,← mul_assoc,mul_comm (S*S),← mul_assoc reciprocal S S,
    reciprocal_ok,one_mul,four,← right_distrib,← right_distrib]
  exact congrArg (fun z : F => z*x) hd.symm

private theorem left_identity (q : C) :
    Z * potentialAt false (M O q) = four (deposit false q + -deposit false (M O q)) := by
  rw [first_loss]
  exact scale_root _

private theorem opposite (x y a b : F) (h : x+y=a+b) : y + -b = -(x + -a) := by
  have hd := congrArg (fun z : F => z+ -b) h
  rw [add_assoc,add_assoc,add_neg_cancel,add_zero] at hd
  rw [← hd,neg_add,neg_neg,← add_assoc,neg_add_cancel,zero_add]

theorem next_value (i : Bool) (q : C) (k : TreeN) :
    Z * valueAt i q (s k) = four (weightAt i q k + -weightAt i q (s k)) := by
  cases i
  · rw [valueAt,weightAt,weightAt,turn_succ]
    exact left_identity _
  have hop := opposite _ _ _ _ ((sum_deposit q k).trans (sum_deposit q (s k)).symm)
  rw [valueAt,weightAt,weightAt,hop,turn_succ]
  change Z * -potentialAt false (M O (turn q k)) = _
  rw [mul_neg,left_identity,four,four,neg_add,neg_add]

private theorem seven (x : F) : Z*x = four x + (x+x) + x := by
  rw [r162SevenQ_eq_natCast]
  change ofQ (𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟙 + (𝟘 : QStar)))))))) * x = _
  simp only [ofQ_add,ofQ_one,add_zero,right_distrib,one_mul,four,add_assoc]

private theorem balance (i : Bool) (q : C) (k : TreeN) :
    Z * valueAt i q k = Z * (H * capacity q) + Z * valueAt i q (s k)
      + -(Z * weightAt i q k) := by
  have hc : capacity (turn q k) = capacity q := congrArg (fun z : F => H*z) (turn_norm q k)
  rw [← left_distrib,← mul_neg,← left_distrib,weightAt,local_change,hc,valueAt,
    valueAt,turn_succ,increment,← add_assoc,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

private def quad (x : PE) := (x+x)+(x+x)

private theorem half_poly (x y z : F) :
    four (x + -y) + -four (y + -z) + (four y + (y+y) + y) =
      four x + -y + four z := by
  let a := PE.var o
  let b := PE.var u
  let r := PE.var TreeN.two
  exact polyCheck_sound (lookup [x,y,z]) (show polyCheck
    (quad (a + -b) + -quad (b + -r) + (quad b + (b+b) + b))
    (quad a + -b + quad r) = true from by decide +kernel)

private theorem full_poly (x y z : F) :
    (four x + -y + four z) + (four x + -y + four z) =
      eight x + -(y+y) + eight z := by
  let a := PE.var o
  let b := PE.var u
  let r := PE.var TreeN.two
  let t := quad a + -b + quad r
  exact polyCheck_sound (lookup [x,y,z]) (show polyCheck
    (t+t) (quad a + quad a + -(b+b) + (quad r + quad r)) = true from by decide +kernel)

private theorem start_poly (x y z : F) :
    four x + -y + four z + four (x + -y) + -(four x + (x+x) + x) =
      x + -(four y + y) + four z := by
  let a := PE.var o
  let b := PE.var u
  let r := PE.var TreeN.two
  exact polyCheck_sound (lookup [x,y,z]) (show polyCheck
    (quad a + -b + quad r + quad (a + -b) + -(quad a + (a+a) + a))
    (a + -(quad b + b) + quad r) = true from by decide +kernel)

private theorem half_scale (i : Bool) (q : C) (k : TreeN) :
    Z * (H * capacity q) = four (weightAt i q k) + -weightAt i q (s k)
       + four (weightAt i q (s (s k))) := by
  have h (x y a b : F) (e : x=a+y+ -b) : a = x + -y + b := by
    rw [e,add_right_comm (a+y),add_assoc a,add_neg_cancel,add_zero,add_assoc,
      neg_add_cancel,add_zero]
  have he := h _ _ _ _ (balance i q (s k))
  rw [next_value,next_value,seven (weightAt i q (s k)),half_poly] at he
  exact he

theorem scale (i : Bool) (q : C) (k : TreeN) :
    Z * capacity q = eight (weightAt i q k) + -(weightAt i q (s k) + weightAt i q (s k))
      + eight (weightAt i q (s (s k))) := by
  have h : Z * capacity q = Z * (H * capacity q) + Z * (H * capacity q) := by
    rw [← left_distrib,← right_distrib,c109_half_double,one_mul]
  rw [h,half_scale i q k,full_poly]

theorem start_value (i : Bool) (q : C) (k : TreeN) :
    Z * valueAt i q k = weightAt i q k + -(four (weightAt i q (s k)) + weightAt i q (s k))
      + four (weightAt i q (s (s k))) := by
  rw [balance,half_scale i q k,next_value,seven (weightAt i q k),start_poly]

abbrev Triple := F × F × F

def row (p : N) (q : C) (i : Bool) (k n : TreeN) :=
  normalizer * ffDRPRecordE p apparatus u (turn q k).1 (-(turn q k).2) n i

def window (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN) : Triple :=
  (row p q i k (hold k),row p q i (s k) (hold (s k)),
    row p q i (s (s k)) (hold (s (s k))))

def twoRows (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN) : C :=
  (row p q i k (hold k),row p q i (s k) (hold (s k)))

def seventh : F := ofQ (inv r162SevenQ)
def calibrate (r : Triple) := seventh * (eight r.1 + -(r.2.1 + r.2.1) + eight r.2.2)
def first (r : Triple) := seventh * (r.1 + -(four r.2.1 + r.2.1) + four r.2.2)
def following (r : C) := seventh * four (r.1 + -r.2)

theorem row_eq (p : N) (q : C) (i : Bool) (k n : TreeN) :
    row p q i k n = weightAt i q k := by
  rw [row,hardware,← mul_assoc,fixed_scale,one_mul]
  rfl

theorem row_pair (p : N) (q : C) (i : Bool) (k n : TreeN) :
    row p q i k n = normalizer *
      (if i then (NullPair.pair p q k n).2 else (NullPair.pair p q k n).1) := by
  rw [row_eq,NullPair.deposits]
  cases i
  · change weightAt false q k = normalizer * ((G+G)*weightAt false q k)
    rw [← mul_assoc,fixed_scale,one_mul]
  · change weightAt true q k = normalizer * ((G+G)*weightAt true q k)
    rw [← mul_assoc,fixed_scale,one_mul]

theorem cancel_seven (x : F) : seventh * (Z*x) = x := by
  rw [seventh,← mul_assoc,← ofQ_mul,mul_comm (inv r162SevenQ),
    TField.mul_inv_cancel' (LocalStar.ne_zero_of_pos r162SevenQ_pos),ofQ_one,one_mul]

theorem calibrated (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN) :
    calibrate (window p q i hold k) = capacity q := by
  dsimp only [calibrate,window]
  rw [row_eq,row_eq,row_eq,← scale,cancel_seven]

theorem first_eq (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN) :
    first (window p q i hold k) = valueAt i q k := by
  dsimp only [first,window]
  rw [row_eq,row_eq,row_eq,← start_value,cancel_seven]

theorem following_eq (p : N) (q : C) (i : Bool) (hold : TreeN → TreeN) (k : TreeN) :
    following (twoRows p q i hold k) = valueAt i q (s k) := by
  dsimp only [following,twoRows]
  rw [row_eq,row_eq,← next_value,cancel_seven]

theorem separate (p : N) (q : C) (k l : TreeN) (a b : TreeN → TreeN) :
    calibrate (window p q false a k) = calibrate (window p q true b l) := by
  rw [calibrated,calibrated]

end CNNA.PaperEPrototype.SingleArm
