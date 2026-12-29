import Std

open Std Lean.Grind
open Lean.Grind.OrderedRing
attribute [local instance] Lean.Grind.Semiring.natCast
namespace CNNA.D2

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1600000

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

@[instance_reducible] def decEqFromOrder {A : Type} [LE A] [IsPartialOrder A] [DecidableLE A] :
        DecidableEq A :=
    fun a b => decidable_of_iff (a ≤ b ∧ b ≤ a) Std.le_antisymm_iff

@[instance_reducible] def decLtFromOrder {A : Type} [LE A] [LT A] [LawfulOrderLT A] [DecidableLE A] :
        DecidableLT A :=
    fun a b => decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) Std.lt_iff_le_and_not_ge.symm

attribute [local instance] decEqFromOrder decLtFromOrder

theorem tri (a b : R) : a < b ∨ a=b ∨ b < a := by
    by_cases h : a ≤ b
    · by_cases k : b ≤ a
      · exact .inr (.inl (Std.le_antisymm h k))
      · exact .inl (Std.lt_iff_le_and_not_ge.mpr ⟨h,k⟩)
    · exact .inr (.inr (Std.lt_iff_le_and_not_ge.mpr
        ⟨(Std.le_total (a := a) (b := b)).resolve_left h,h⟩))

theorem scaleL {a b c : R} (h : a ≤ b) (p : 0 ≤ c) : c*a ≤ c*b := by
    by_cases k : b ≤ a
    · rw [Std.le_antisymm h k]
      exact Std.le_refl _
    by_cases z : c ≤ 0
    · rw [Std.le_antisymm z p,Semiring.zero_mul,Semiring.zero_mul]
      exact Std.le_refl _
    exact Preorder.le_of_lt (mul_lt_mul_of_pos_left
        (Std.lt_iff_le_and_not_ge.mpr ⟨h,k⟩) (Std.lt_iff_le_and_not_ge.mpr ⟨p,z⟩))

theorem scaleR {a b c : R} (h : a ≤ b) (p : 0 ≤ c) : a*c ≤ b*c := by
    rw [CommSemiring.mul_comm a c,CommSemiring.mul_comm b c]
    exact scaleL h p

theorem nn {a b : R} (h : 0 ≤ a) (p : 0 ≤ b) : 0 ≤ a*b := by
    have r := scaleL p h
    rw [Semiring.mul_zero] at r
    exact r

theorem pullR {a b c : R} (p : 0 < c) : a*c ≤ b*c ↔ a ≤ b := by
    constructor
    · intro h
      by_cases k : a ≤ b
      · exact k
      · have f := (Std.lt_iff_le_and_not_ge
            (a := b) (b := a)).mpr ⟨(Std.le_total (a := a) (b := b)).resolve_left k,k⟩
        exact False.elim (Preorder.not_ge_of_lt (mul_lt_mul_of_pos_right f p) h)
    · exact fun h => scaleR h (Preorder.le_of_lt p)

theorem pullL {a b c : R} (p : 0 < c) : c*a ≤ c*b ↔ a ≤ b := by
    rw [CommSemiring.mul_comm c a,CommSemiring.mul_comm c b]
    exact pullR p

theorem pullStrict {a b c : R} (p : 0 < c) : a*c < b*c ↔ a < b := by
    rw [Std.lt_iff_le_and_not_ge, pullR p, pullR p, Std.lt_iff_le_and_not_ge]

theorem invPositive {a : R} (p : 0 < a) : 0 < a⁻¹ := by
    apply (pullStrict p).mp
    rw [Semiring.zero_mul, Field.inv_mul_cancel (Preorder.ne_of_gt p)]
    exact zero_lt_one

theorem proveDec {P : Prop} [Decidable P] (k : ¬ P → False) : P := Decidable.byContradiction k

def mag (x : R) : R := if x ≤ 0 then -x else x

theorem mag_bounds (x : R) : -mag x ≤ x ∧ x ≤ mag x ∧ 0 ≤ mag x := by
    unfold mag
    split <;> (refine proveDec (fun hcontra => ?_); grind)

theorem mag_le {x b : R} (h : -b ≤ x) (g : x ≤ b) : mag x ≤ b := by
    unfold mag
    split <;> (refine proveDec (fun hcontra => ?_); grind)

theorem mag_zero : mag (0 : R) = 0 := by
    unfold mag
    split <;> (refine proveDec (fun hcontra => ?_); grind)

theorem mag_add (x y : R) : mag (x + y) ≤ mag x + mag y := by
    have := mag_bounds x
    have := mag_bounds y
    apply mag_le <;> (refine proveDec (fun hcontra => ?_); grind)

theorem mag_of_nonneg {x : R} (hx : 0 ≤ x) : mag x = x := by
    unfold mag
    split <;> (refine proveDec (fun hcontra => ?_); grind)

theorem mag_mul (x y : R) : mag (x * y) = mag x * mag y := by
    have h := nn (mag_bounds x).2.2 (mag_bounds y).2.2
    unfold mag at h ⊢
    by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;> by_cases hz : x*y ≤ 0 <;>
        simp only [hx,hy,hz,ite_true,ite_false] at h ⊢ <;>
        apply Std.le_antisymm <;> (refine proveDec (fun hcontra => ?_); grind)

theorem div_cancel {b : R} (hb : 0 < b) (x : R) : (x / b) * b = x := by
    rw [Field.div_eq_mul_inv, Semiring.mul_assoc,
        Field.inv_mul_cancel (Preorder.ne_of_gt hb), Semiring.mul_one]

theorem quotient {x y b : R} (hb : 0 < b) (h : x * b = y) : x = y / b := by
    have p := div_cancel hb y
    have u := (pullR (a := x) (b := y / b) hb).mp (by (refine proveDec (fun hcontra => ?_); grind))
    have v := (pullR (a := y / b) (b := x) hb).mp (by (refine proveDec (fun hcontra => ?_); grind))
    (refine proveDec (fun hcontra => ?_); grind)

theorem div_pos {x b : R} (hx : 0 < x) (hb : 0 < b) : 0 < x / b := by
    rw [Field.div_eq_mul_inv]
    exact mul_pos hx (invPositive hb)

theorem sq (x : R) : 0 ≤ x * x := by
    rcases Std.le_total (a := 0) (b := x) with hp | hn
    · exact nn hp hp
    · have h : 0 ≤ -x := by (refine proveDec (fun hcontra => ?_); grind)
      have p := nn h h
      rw [show -x * -x = x*x by (refine proveDec (fun hcontra => ?_); grind)] at p
      exact p

theorem prod_order {x y z w : R} (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z)
        (hzw : z ≤ w) : x * z ≤ y * w := by
    have p := scaleR hxy hz
    have q := scaleL hzw (show 0 ≤ y by (refine proveDec (fun hcontra => ?_); grind))
    (refine proveDec (fun hcontra => ?_); grind)

def Tail (P : Nat → Prop) : Prop := ∃ i, ∀ j, i ≤ j → P j

theorem Tail.both {P Q : Nat → Prop} (hp : Tail P) (hq : Tail Q) :
        Tail (fun j => P j ∧ Q j) := by
    obtain ⟨i, hi⟩ := hp
    obtain ⟨k, hk⟩ := hq
    exact ⟨i+k, fun j hj => ⟨hi j (by omega), hk j (by omega)⟩⟩

theorem Tail.push {P Q : Nat → Prop} (hp : Tail P) (h : ∀ i, P i → Q i) : Tail Q := by
    obtain ⟨k, hk⟩ := hp
    exact ⟨k, fun i hi => h i (hk i hi)⟩

def Tends (f : Nat → R) (x : R) : Prop :=
    ∀ e : R, 0 < e → Tail (fun i => mag (f i - x) < e)

def Bounded (f : Nat → R) : Prop := ∃ b : R, ∀ i, mag (f i) ≤ b

variable {f g : Nat → R} {x y : R}

theorem fixed (x : R) : Tends (fun _ => x) x := by
    intro e he
    refine ⟨0, fun i _ => ?_⟩
    show mag (x - x) < e
    rw [show x - x = 0 by (refine proveDec (fun hcontra => ?_); grind), mag_zero]
    exact he

theorem Tends.same (h : Tends f x) (e : ∀ i, f i = g i) : Tends g x := by
    rw [← funext e]
    exact h

theorem Tends.plus (hf : Tends f x) (hg : Tends g y) :
        Tends (fun i => f i + g i) (x + y) := by
    intro e he
    have pos := div_pos he (show (0:R) < 2 by (refine proveDec (fun hcontra => ?_); grind))
    have de := div_cancel (show (0:R) < 2 by (refine proveDec (fun hcontra => ?_); grind)) e
    refine ((hf _ pos).both (hg _ pos)).push ?_
    intro i hi
    rw [show f i + g i - (x+y) = (f i-x) + (g i-y) by (refine proveDec (fun hcontra => ?_); grind)]
    have := mag_add (f i-x) (g i-y)
    (refine proveDec (fun hcontra => ?_); grind)

theorem Tends.negate (hf : Tends f x) : Tends (fun i => -f i) (-x) := by
    intro e he
    refine (hf e he).push ?_
    intro i hi
    have := mag_bounds (f i - x)
    have p : mag (-f i - -x) ≤ mag (f i - x) := by apply mag_le <;> (refine proveDec (fun hcontra => ?_); grind)
    (refine proveDec (fun hcontra => ?_); grind)

theorem Tends.minus (hf : Tends f x) (hg : Tends g y) :
        Tends (fun i => f i - g i) (x - y) := by
    rw [show x-y = x + -y by (refine proveDec (fun hcontra => ?_); grind)]
    exact (hf.plus hg.negate).same (fun i => by (refine proveDec (fun hcontra => ?_); grind))

theorem Tends.times (hf : Tends f x) (hg : Tends g y) :
        Tends (fun i => f i * g i) (x * y) := by
    intro e he
    let B := mag x + mag y + 1
    have hp : 0 < B := by
        have := mag_bounds x
        have := mag_bounds y
        unfold B
        (refine proveDec (fun hcontra => ?_); grind)
    let d := e / B
    have hd : 0 < d := div_pos he hp
    refine (((hf d hd).both (hg d hd)).both (hg 1 (by (refine proveDec (fun hcontra => ?_); grind)))).push ?_
    intro i hi
    have u := mag_add ((f i-x)*g i) (x*(g i-y))
    rw [mag_mul (f i-x) (g i), mag_mul x (g i-y)] at u
    rw [show f i*g i-x*y = (f i-x)*g i+x*(g i-y) by (refine proveDec (fun hcontra => ?_); grind)]
    have hstrict : mag (g i) < mag y + 1 := by
        have a := mag_add (g i-y) y
        rw [show g i-y+y=g i by (refine proveDec (fun hcontra => ?_); grind)] at a
        (refine proveDec (fun hcontra => ?_); grind)
    have b := mul_lt_mul_of_pos_left hstrict hd
    have p := scaleR (Preorder.le_of_lt hi.1.1) (mag_bounds (g i)).2.2
    have t := scaleL (Preorder.le_of_lt hi.1.2) (mag_bounds x).2.2
    have dc : d * (mag y + 1) + mag x * d = e := by
        rw [show d*(mag y+1)+mag x*d = d*B by unfold B; (refine proveDec (fun hcontra => ?_); grind)]
        exact div_cancel hp e
    (refine proveDec (fun hcontra => ?_); grind)

theorem Tends.cancel (hg : Tends g y) (hy : 0 < y)
        (h : Tends (fun i => f i * g i) (x * y)) : Tends f x := by
    have hz := h.minus ((fixed x).times hg)
    rw [show x*y - x*y = 0 by (refine proveDec (fun hcontra => ?_); grind)] at hz
    intro e he
    let b := y / 2
    have hb : 0 < b := div_pos hy (by (refine proveDec (fun hcontra => ?_); grind))
    have db : b * 2 = y := div_cancel (by (refine proveDec (fun hcontra => ?_); grind)) y
    refine ((hg b hb).both (hz (e*b) (mul_pos he hb))).push ?_
    intro i hi
    have l := mag_bounds (g i-y)
    have p : b ≤ g i := by (refine proveDec (fun hcontra => ?_); grind)
    have q := hi.2
    rw [show f i*g i-x*g i-0=(f i-x)*g i by (refine proveDec (fun hcontra => ?_); grind), mag_mul,
        mag_of_nonneg (show 0 ≤ g i by (refine proveDec (fun hcontra => ?_); grind))] at q
    have r := scaleL p (mag_bounds (f i-x)).2.2
    exact (pullStrict hb).mp (by (refine proveDec (fun hcontra => ?_); grind))

theorem Tends.divided (hf : Tends f x) (hg : Tends g y)
        (hy : 0 < y) (hp : ∀ i, 0 < g i) :
        Tends (fun i => f i / g i) (x / y) := by
    apply hg.cancel hy
    rw [div_cancel hy]
    exact hf.same (fun i => (div_cancel (hp i) (f i)).symm)

theorem Tends.squeeze {b : Nat → R} (hb : Tends b 0)
        (p : ∀ i, mag (f i-x) ≤ b i) : Tends f x := by
    intro e he
    refine (hb e he).push ?_
    intro i hi
    have := mag_bounds (b i-0)
    have := p i
    (refine proveDec (fun hcontra => ?_); grind)

theorem Tends.error (h : Tends f x) : Tends (fun i => mag (f i-x)) 0 := by
    intro e he
    refine (h e he).push ?_
    intro i hi
    rw [show mag (f i-x)-0=mag (f i-x) by (refine proveDec (fun hcontra => ?_); grind), mag_of_nonneg (mag_bounds _).2.2]
    exact hi

theorem Tends.bounded (h : Tends f x) : Bounded f := by
    obtain ⟨k,hk⟩ := h 1 (by (refine proveDec (fun hcontra => ?_); grind))
    have fin : ∀ n : Nat, ∃ d : R, 0 ≤ d ∧ ∀ j, j < n → mag (f j) ≤ d := by
        intro n
        induction n with
        | zero => exact ⟨0, by (refine proveDec (fun hcontra => ?_); grind), fun j hj => by omega⟩
        | succ n ih =>
            obtain ⟨d,hd,hs⟩ := ih
            have := mag_bounds (f n)
            refine ⟨d+mag (f n), by (refine proveDec (fun hcontra => ?_); grind), ?_⟩
            intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | hj'
            · have := hs j hj'
              (refine proveDec (fun hcontra => ?_); grind)
            · subst j
              (refine proveDec (fun hcontra => ?_); grind)
    obtain ⟨d,hd,hs⟩ := fin k
    have := mag_bounds x
    refine ⟨d+mag x+1, ?_⟩
    intro i
    rcases Nat.lt_or_ge i k with hi | hi
    · have := hs i hi
      (refine proveDec (fun hcontra => ?_); grind)
    · have a := hk i hi
      have b := mag_add (f i-x) x
      rw [show f i-x+x = f i by (refine proveDec (fun hcontra => ?_); grind)] at b
      (refine proveDec (fun hcontra => ?_); grind)

end CNNA.D2
