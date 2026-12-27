import Phase3_0270.Trajectory

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_pair
local notation "I" => omegaHaarCompletion_responseIterate
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

local notation "S" => r162SqrtSevenReal

def reciprocal : F := S*ofQ (inv r162SevenQ)
def quadForm (q : C) := O.2*(q.2*q.2 + -(q.1*q.1)) + (O.1+O.1)*(q.1*q.2)
def firstPotential (q : C) := reciprocal*(H*quadForm q)
def potentialAt (i : Bool) (q : C) := if i then -firstPotential q else firstPotential q
def increment (i : Bool) (q r : C) := potentialAt i r + -potentialAt i q
def halfMeasure (n : TreeN) := num n * H

theorem reciprocal_ok : reciprocal*S = 𝟙 := by
  rw [reciprocal,mul_right_comm,r162SqrtSevenReal_square,← ofQ_mul,
    TField.mul_inv_cancel' (LocalStar.ne_zero_of_pos r162SevenQ_pos),ofQ_one]

theorem half_cancel (x : F) : H*(x+x) = x := by
  rw [left_distrib,← right_distrib,c109_half_double,one_mul]

private theorem rotated (c d x y : F) :
    let a := c*x + -(d*y)
    let b := d*x+c*y
    d*(b*b + -(a*a))+(c+c)*(a*b) =
      (c*c+d*d)*(d*(x*x + -(y*y))+(c+c)*(x*y)) := by
  let c' := PE.var o
  let d' := PE.var u
  let x' := PE.var TreeN.two
  let y' := PE.var (s TreeN.two)
  let a := c'*x' + -(d'*y')
  let b := d'*x'+c'*y'
  exact polyCheck_sound (lookup [c,d,x,y]) (show polyCheck
    (d'*(b*b + -(a*a))+(c'+c')*(a*b))
    ((c'*c'+d'*d')*(d'*(x'*x' + -(y'*y'))+(c'+c')*(x'*y'))) = true from by decide +kernel)

theorem form_difference (q : C) :
    quadForm (M O q) + -quadForm q = O.2*(q.1*q.1 + -(q.2*q.2)) + O.2*(q.1*q.1 + -(q.2*q.2)) := by
  have he : O.1*O.1+O.2*O.2 = 𝟙 := c109_coord_unit o apparatus.out
  unfold quadForm r173RotationMul
  dsimp only
  rw [rotated O.1 O.2 q.1 q.2,he,one_mul,add_sub_add_right,← mul_neg O.2 (q.2*q.2 + -(q.1*q.1)),neg_add,neg_neg,
    add_comm (-(q.2*q.2))]

theorem first_increment (q : C) :
    firstPotential (M O q) + -firstPotential q = (H*H)*(q.1*q.1 + -(q.2*q.2)) := by
  have hh : H*H = ofQ quarterQ := by
    have hc : H*H+H*H = H := by rw [← left_distrib,c109_half_double,mul_one]
    have hq : ofQ quarterQ+ofQ quarterQ = H := by rw [← ofQ_add,quarter_double,halfR_agree]
    have he := congrArg (fun x : F => H*x) (hc.trans hq.symm)
    rwa [half_cancel,half_cancel] at he
  rw [firstPotential,firstPotential,← mul_neg,← left_distrib,← mul_neg,← left_distrib,
    form_difference,half_cancel,binary_second apparatus.out,hh,← mul_assoc,
    mul_left_comm reciprocal,reciprocal_ok,mul_one]

theorem local_change (i : Bool) (q : C) :
    deposit i q = H*capacity q + increment i q (M O q) := by
  let a := q.1*q.1
  let b := q.2*q.2
  have hc : H*capacity q = (H*H)*(a+b) := (mul_assoc _ _ _).symm
  have hd (x y : F) : (H*H)*(x+y)+(H*H)*(x+ -y) = H*x := by
    rw [← left_distrib,add_add_add_comm,add_neg_cancel,add_zero,mul_assoc,half_cancel]
  rw [hc]
  cases i
  · change H*a = _ + (firstPotential (M O q) + -firstPotential q)
    rw [first_increment]
    exact (hd a b).symm
  · change H*b = _ + (-firstPotential (M O q) + - -firstPotential q)
    rw [← neg_add,first_increment,← mul_neg,neg_add,neg_neg,add_comm a b,add_comm (-(q.1*q.1))]
    exact (hd b a).symm

theorem half_next (n : TreeN) : halfMeasure (s n) = halfMeasure n+H := by
  rw [halfMeasure,halfMeasure,← TreeN.add_one,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul]

theorem endpoints (i : Bool) (q : C) (k : TreeN) :
    acc i q k = halfMeasure k * capacity q + increment i q (turn q k) := by
  induction k with
  | nil =>
    change 𝟘 = halfMeasure o * capacity q + increment i q (turn q o)
    rw [turn_zero,increment,add_neg_cancel,add_zero,halfMeasure,show num o = 𝟘 from rfl,zero_mul,zero_mul]
  | cons d n ih =>
    cases d
    change acc i q n + deposit i (turn q n) =
      halfMeasure (s n)*capacity q + increment i q (turn q (s n))
    have hu : capacity (turn q n) = capacity q := congrArg (fun x : F => H*x) (turn_norm q n)
    rw [ih,local_change,hu,turn_succ,half_next,right_distrib,add_add_add_comm]
    unfold increment
    rw [add_comm (potentialAt i (M O (turn q n))),add_add_add_comm (potentialAt i (turn q n)),add_neg_cancel,zero_add,add_comm (-(potentialAt i q))]

end CNNA.PaperEPrototype
