import NativeDwellBudgetDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless C102 PolyId
open CNNA.PaperFCutCompetition CNNA.PaperFCollectiveCompetition
open CNNA.PaperFBlindAccess CNNA.PaperFDwellBudget
namespace CNNA.PaperFAlternatingAccess

local notation "Q" => QStar
local notation "Ch" k => Child (r248Arity k)
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "E" => omegaHaarCompletion_energy

def den (a d : Q) : Q := (𝟙+a)*(𝟙+a)+d*d

def potential (a d x y : Q) : Q :=
  (𝟙+a)*(𝟙+a)*(x*x + -(y*y)) + -((d+d)*(𝟙+a)*x*y)

theorem one_turn (a d x y : Q) :
    potential a d x y + potential a d (y+d*x) (a*x) =
      den a d * ((x*x)*(𝟙 + -(a*a))) := by
  let b := PE.var o
  let c := PE.var TreeN.one
  let u := PE.var TreeN.two
  let v := PE.var (s TreeN.two)
  let t := PE.one + b
  let r := v+c*u
  let q := b*u
  unfold potential den
  exact polyCheck_sound (lookup [a,d,x,y]) (show polyCheck
    ((t*t*(u*u+ -(v*v)) + -((c+c)*t*u*v)) + (t*t*(r*r+ -(q*q)) + -((c+c)*t*r*q)))
    ((t*t+c*c)*((u*u)*(PE.one+ -(b*b)))) = true from by decide +kernel)

def pay (k : TreeN) (i j : Ch k) (A : Coeff) (m : TreeN) : TreeN → Q
  | [] => 𝟘
  | _::n => lost k i A m + -(pay k j i (damp k i A m) m n)

def rem (k : TreeN) (i j : Ch k) (A : Coeff) (m : TreeN) : TreeN → Q
  | [] => potential (decay k m) (coupling k m) (A i.idx) (A j.idx)
  | _::n => -(rem k j i (damp k i A m) m n)

theorem finite_bias (k : TreeN) (i j : Ch k) (hi : i ≠ j) (A : Coeff) (m n : TreeN) :
    den (decay k m) (coupling k m) * pay k i j A m n + rem k i j A m n =
      potential (decay k m) (coupling k m) (A i.idx) (A j.idx) := by
  induction n generalizing i j A with
  | nil => rw [pay,rem,mul_zero,zero_add]
  | cons c n ih =>
    rw [pay,rem,left_distrib,mul_neg,add_assoc,← neg_add,ih j i (Ne.symm hi),
      damp_selected,damp_neighbor k i j (Ne.symm hi),lost,← one_turn,
      add_assoc,add_neg_cancel,add_zero]

def payActual (p : N) (k : TreeN) (i j : Ch k) (A : Coeff) (m : TreeN) : TreeN → TreeR Q
  | [] => 𝟘
  | _::n => E p (radiation p k i A m) + -(payActual p k j i (damp k i A m) m n)

theorem pay_exact (p : N) (k : TreeN) (i j : Ch k) (A : Coeff) (m n : TreeN) :
    payActual p k i j A m n = ofQ (pay k i j A m n) := by
  induction n generalizing i j A with
  | nil => exact ofQ_zero.symm
  | cons c n ih => rw [payActual,pay,outlet_loss,ih,ofQ_add,ofQ_neg]

theorem opposite_bias (p : N) (k : TreeN) (i j : Ch k) (hi : i ≠ j) (m n : TreeN) :
    let a := decay k m
    let d := coupling k m
    let A := pair k i j 𝟙
    ofQ (den a d) * payActual p k i j A m n + ofQ (rem k i j A m n) =
      ofQ ((d+d)*(𝟙+a)) := by
  dsimp only
  rw [pay_exact,← ofQ_mul,← ofQ_add,finite_bias k i j hi,pair_left k i j hi,
    pair_right k i j hi,potential,neg_mul_neg,add_neg_cancel,mul_zero,
    zero_add,mul_one,mul_neg,mul_one,neg_neg]

theorem positive_bias (k m : TreeN) :
    let a := decay k (s m)
    let d := coupling k (s m)
    𝟘 < den a d ∧ 𝟘 < (d+d)*(𝟙+a) := by
  have ha := (decay_interval k (s m)).1
  have hd := (coupling_interval k m).1
  have ht := TOField.lt_trans TOField.zero_lt_one
    (TOField.lt_add_of_pos_right (x := 𝟙) ha)
  exact ⟨TOField.lt_trans (TOField.mul_pos ht ht)
    (TOField.lt_add_of_pos_right (TOField.mul_pos hd hd)),
    TOField.mul_pos (TOField.lt_trans hd (TOField.lt_add_of_pos_right hd)) ht⟩

end CNNA.PaperFAlternatingAccess
