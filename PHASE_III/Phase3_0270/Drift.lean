import Phase3_0270.SeparateCells

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperFOutletLimit
open CNNA.LocalGate CNNA.IntrinsicCounter
namespace CNNA.PaperECalibration

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "H" => c109Half
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)


def margin (k : TreeN) := increment false ideal (turn ideal k)
def drift (a : F) (n m : TreeN) := num n*(a*H) + -num m

def Meter (i : Bool) (a : F) (A : TreeN → TreeN) : Prop :=
  ∀ n, num (A n) ≤ a*acc i ideal n ∧ a*acc i ideal n < num (A n)+𝟙

def Tail (A B : TreeN → TreeN) (N : TreeN) : Prop :=
  ∀ n, L N n → A (s n)+B (s n) = s (A n+B n)

theorem suble {x y z : F} : x + -y ≤ z ↔ x ≤ z+y := by
  constructor
  · intro h
    have r := TreeR.add_le_add_right y h
    rwa [add_assoc,neg_add_cancel,add_zero] at r
  · intro h
    have r := TreeR.add_le_add_right (-y) h
    rwa [add_assoc,add_neg_cancel,add_zero] at r

theorem sublt {x y z : F} : x + -y < z ↔ x < z+y := by
  constructor
  · intro h
    have r := TreeR.add_lt_add_right y h
    rwa [add_assoc,neg_add_cancel,add_zero] at r
  · intro h
    have r := TreeR.add_lt_add_right (-y) h
    rwa [add_assoc,add_neg_cancel,add_zero] at r

theorem negative {x y : F} (h : x ≤ y) : -y ≤ -x := by
  rw [TreeR.le_def,neg_neg,add_comm]
  exact h

theorem pluslt {x y a b : F} (h : x < y) (g : a ≤ b) : x+a < y+b :=
  TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right a h) (TreeR.add_le_add_left y g)

theorem ltplus {x y a b : F} (h : x ≤ y) (g : a < b) : x+a < y+b := by
  rw [add_comm x,add_comm y]
  exact pluslt g h

theorem strictneg {x y : F} (h : x < y) : -y < -x := by
  rw [TreeR.lt_def,neg_neg,add_comm]
  exact h

theorem ltgap {x y : F} : 𝟘 < x + -y ↔ y < x :=
  ⟨(TreeR.pos_iff _).1,(TreeR.pos_iff _).2⟩

theorem legap {x y : F} : 𝟘 ≤ x + -y ↔ y ≤ x :=
  ⟨(TreeR.nonneg_iff _).1,(TreeR.nonneg_iff _).2⟩

theorem cast_le {i j : TreeN} (h : L i j) : num i ≤ num j := ofQ_le_ofQ (TOField.natCast_le h)

theorem anti_cast {i j : TreeN} (h : num i ≤ num j) : L i j := by
  exact TreeN.le_of_not_lt (fun g => TreeR.not_lt_of_le h (ofQ_lt_ofQ (TOField.natCast_lt g)))

theorem linear_form (a : F) (i : Bool) (n : TreeN) :
    a * acc i ideal n = num n*(a*H) + a*increment i ideal (turn ideal n) := by
  rw [endpoints,ideal_unit,mul_one,left_distrib,halfMeasure,mul_left_comm]

theorem reverse_margin (n : TreeN) : increment true ideal (turn ideal n) = -margin n := by
  change -firstPotential _ + - -firstPotential _ = -(_ + -_)
  rw [neg_add]
  rfl

theorem bounded {a : F} (ha : 𝟘 < a) {i : Bool} {A : TreeN → TreeN} (h : Meter i a A) (n : TreeN) :
    -(𝟙+a) ≤ drift a n (A n) ∧ drift a n (A n) ≤ 𝟙+a := by
  have b := potential_change i ideal n
  have c := change_strict (𝟙:F) TreeR.zero_lt_one
  rw [ideal_unit] at b
  let d := a*increment i ideal (turn ideal n)
  have hlo : d ≤ a := by
    have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ha)
      (TreeR.le_trans b.1 (TreeR.le_of_lt c))
    rwa [mul_one] at t
  have hhi : -d ≤ a := by
    have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ha)
      (TreeR.le_trans b.2 (TreeR.le_of_lt c))
    rwa [mul_one,mul_neg] at t
  have g := h n
  rw [linear_form] at g
  have pos := (legap.mpr g.1)
  have neg := TreeR.add_le_add_right (-num (A n)) (TreeR.le_of_lt g.2)
  rw [add_right_comm,add_right_comm (num (A n)),add_neg_cancel,zero_add] at neg
  rw [add_right_comm] at pos
  change 𝟘 ≤ drift a n (A n)+d at pos
  change drift a n (A n)+d ≤ 𝟙 at neg
  have fin := TreeR.add_le_add neg hhi
  rw [add_assoc,add_neg_cancel,add_zero] at fin
  have lo := TreeR.add_le_add (negative hlo) pos
  rw [add_zero,add_left_comm,neg_add_cancel,add_zero] at lo
  have t := TreeR.add_le_add_right a (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
  rw [zero_add] at t
  exact ⟨TreeR.le_trans (negative t) lo,fin⟩

theorem tail_plus {A B : TreeN → TreeN} {N : TreeN} (h : Tail A B N) (n : TreeN) :
    A (N+n)+B (N+n) = A N+B N+n := by
  induction n with
  | nil => rw [show ([] : TreeN) = o from rfl,TreeN.add_zero,TreeN.add_zero]
  | cons d n ih =>
    cases d
    change A (N+s n)+B (N+s n) = A N+B N+s n
    rw [TreeN.add_succ,h _ (TreeN.le_add N n),ih,TreeN.add_succ]

theorem slope {x T : F} (h : ∀ n : TreeN, num n*x ≤ T) : x ≤ 𝟘 := by
  apply TreeR.le_of_not_lt
  intro hp
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart x 𝟘)
  obtain ⟨n,hn⟩ := TreeR.archimedean (d*T)
  have hs := TreeR.mul_lt_mul_of_pos_left hp hn
  rw [← mul_assoc,hd,one_mul,mul_comm x] at hs
  exact TreeR.not_lt_of_le (h n) hs

theorem bounded_affine {x y T : F} (h : ∀ n : TreeN, -T ≤ num n*x+y ∧ num n*x+y ≤ T) :
    x = 𝟘 := by
  have ha := slope (x:=x) (T:=T+ -y) fun n => by
    have g := TreeR.add_le_add_right (-y) (h n).2
    rwa [add_assoc,add_neg_cancel,add_zero] at g
  have hb := slope (x:= -x) (T:=T+y) fun n => by
    have g := TreeR.add_le_add_right y (negative (h n).1)
    rw [neg_neg,neg_add,add_assoc,neg_add_cancel,add_zero,← mul_neg] at g
    exact g
  have hc := negative hb
  rw [neg_neg,neg_zero] at hc
  exact TreeR.le_antisymm ha hc

theorem rate_sum {A B : TreeN → TreeN} {a b : F} {N : TreeN}
    (ha : 𝟘 < a) (hb : 𝟘 < b) (h : Meter false a A) (g : Meter true b B)
    (ht : Tail A B N) : a+b = 𝟙+𝟙 := by
  let r := a*H+b*H
  let T := (𝟙+a)+(𝟙+b)
  have hh (n : TreeN) : -T ≤ num n*(r+ -𝟙)+(num N*r + -num (A N+B N)) ∧
      num n*(r+ -𝟙)+(num N*r + -num (A N+B N)) ≤ T := by
    have a1 := bounded ha h (N+n)
    have b1 := bounded hb g (N+n)
    have e : drift a (N+n) (A (N+n))+drift b (N+n) (B (N+n)) =
        num n*(r+ -𝟙)+(num N*r + -num (A N+B N)) := by
      unfold drift
      rw [add_add_add_comm,← left_distrib,← neg_add,← TreeR.natR_add (A _),tail_plus ht,
        TreeR.natR_add N,TreeR.natR_add (A N+B N),right_distrib,neg_add,add_add_add_comm,
        add_comm (num N * _ + _),left_distrib (num n) r,mul_neg,mul_one]
    rw [← e]
    exact ⟨by unfold T; rw [neg_add]; exact TreeR.add_le_add a1.1 b1.1,
      TreeR.add_le_add a1.2 b1.2⟩
  have hr := congrArg (fun x : F => x+𝟙) (bounded_affine hh)
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hr
  have e := congrArg (fun x : F => x+x) hr
  change a*H+b*H+(a*H+b*H) = 𝟙+𝟙 at e
  rwa [← right_distrib,← left_distrib,c109_half_double,mul_one] at e

end CNNA.PaperECalibration
