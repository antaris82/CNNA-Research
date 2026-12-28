import TreeAnalysis.RationalOrder
import LocalStar.PolyIdentity
import PrimitiveTree.UnaryPaths

open CSR CRing TField TOField
namespace LocalStar.Rootless.RationalQuarterCrossing
open PolyId
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def defect (a : Q) : Q := 𝟙 + -(a*a)
def gap (a : Q) : Q := 𝟙 + -a

def norm (a : Q) (z : Q × Q) : Q := z.1*z.1 + defect a*(z.2*z.2)
def step (a : Q) (z : Q × Q) : Q × Q :=
    (a*z.1 + -(defect a*z.2),z.1+a*z.2)
def orbit (a : Q) (n : TreeN) (z : Q × Q) : Q × Q := UnaryPath.iterate (step a) n z

theorem orbit_shift (a : Q) (n : TreeN) (z : Q × Q) :
    orbit a n (step a z) = orbit a (s n) z := by
    induction n with
    | nil => rfl
    | cons i n ih =>
      cases i
      exact congrArg (step a) ih

theorem norm_step (a : Q) (z : Q × Q) : norm a (step a z) = norm a z := by
    let A := PE.var o
    let X := PE.var TreeN.one
    let Y := PE.var TreeN.two
    let D := PE.one + -(A*A)
    let U := A*X + -(D*Y)
    let V := X+A*Y
    have h : polyCheck (U*U+D*(V*V)) (X*X+D*(Y*Y)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,z.1,z.2]) h

theorem norm_orbit (a : Q) (n : TreeN) (z : Q × Q) : norm a (orbit a n z) = norm a z := by
    induction n with
    | nil => rfl
    | cons i n ih =>
      cases i
      change norm a (step a (orbit a n z)) = norm a z
      rw [norm_step,ih]

theorem gap_pos (a : Q) (ha : a < 𝟙) : 𝟘 < gap a := by
    unfold gap
    have h := TOField.add_lt_add_right (-a) ha
    rw [add_neg_cancel] at h
    exact h

theorem defect_bounds (a : Q) (ha : 𝟘 ≤ a) (hb : a ≤ 𝟙) :
    gap a ≤ defect a ∧ defect a ≤ 𝟙 := by
    have h := TOField.mul_le_mul_of_nonneg_left ha hb
    rw [mul_one] at h
    constructor
    · exact TOField.add_le_add_left 𝟙 (TOField.neg_le_neg h)
    · have h' := TOField.neg_le_neg (TOField.mul_nonneg ha ha)
      rw [neg_zero] at h'
      have h'' := TOField.add_le_add_left (𝟙 : Q) h'
      rw [add_zero] at h''
      exact h''

theorem nonneg_sum (a : Q) (z : Q × Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙)
    (hx : 𝟘 ≤ z.1) (hy : 𝟘 ≤ z.2) (hn : norm a z = 𝟙) : 𝟙 ≤ z.1+z.2 := by
    apply TOField.le_of_not_lt
    intro h
    have h1 := TOField.add_le_add (TOField.le_refl z.1) hy
    rw [add_zero] at h1
    have h2 := TOField.add_le_add hx (TOField.le_refl z.2)
    rw [zero_add] at h2
    have hx1 := TOField.le_of_lt (TOField.lt_of_le_of_lt h1 h)
    have hy1 := TOField.le_of_lt (TOField.lt_of_le_of_lt h2 h)
    have hx2 := TOField.mul_le_mul_of_nonneg_left hx hx1
    rw [mul_one] at hx2
    have hy2 := TOField.mul_le_mul_of_nonneg_left hy hy1
    rw [mul_one] at hy2
    have hd := (defect_bounds a ha (TOField.le_of_lt hb)).2
    have hy3 := TOField.mul_le_mul_of_nonneg_right (TOField.mul_nonneg hy hy) hd
    rw [one_mul] at hy3
    have he := TOField.add_le_add hx2 (TOField.le_trans hy3 hy2)
    change norm a z ≤ z.1+z.2 at he
    rw [hn] at he
    exact TOField.not_lt_of_le he h

theorem decrease (a : Q) (z : Q × Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙)
    (hx : 𝟘 ≤ z.1) (hy : 𝟘 ≤ z.2) (hn : norm a z = 𝟙) :
    (step a z).1 + gap a ≤ z.1 := by
    have hg := TOField.le_of_lt (gap_pos a hb)
    have h := TOField.mul_le_mul_of_nonneg_left hg (nonneg_sum a z ha hb hx hy hn)
    rw [mul_one,left_distrib] at h
    have hd := (defect_bounds a ha (TOField.le_of_lt hb)).1
    have h' := TOField.add_le_add (TOField.le_refl (gap a*z.1)) (TOField.mul_le_mul_of_nonneg_right hy hd)
    have he := TOField.le_trans h h'
    have id : z.1 + -(step a z).1 = gap a*z.1 + defect a*z.2 := by
      let A := PE.var o
      let X := PE.var TreeN.one
      let Y := PE.var TreeN.two
      let D := PE.one + -(A*A)
      have h : polyCheck (X + -(A*X + -(D*Y))) ((PE.one + -A)*X+D*Y) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [a,z.1,z.2]) h
    rw [← id] at he
    have hh := TOField.add_le_add_left (step a z).1 he
    rw [add_comm z.1,← add_assoc,add_neg_cancel,zero_add] at hh
    exact hh

theorem next_y (a : Q) (z : Q × Q) (ha : 𝟘 ≤ a) (hx : 𝟘 ≤ z.1) (hy : 𝟘 ≤ z.2) :
    𝟘 ≤ (step a z).2 := by
    change 𝟘 ≤ z.1+a*z.2
    have h := TOField.add_le_add hx (TOField.mul_nonneg ha hy)
    rw [zero_add] at h
    exact h

def Crossing (a : Q) (z : Q × Q) (n : TreeN) : Prop :=
    𝟘 ≤ (orbit a n z).1 ∧ 𝟘 ≤ (orbit a n z).2 ∧
    (orbit a (s n) z).1 ≤ 𝟘 ∧ 𝟘 ≤ (orbit a (s n) z).2

def firstCross (a : Q) : TreeN → Q × Q → TreeN
    | [], _ => o
    | _::fuel, z => if (step a z).1 ≤ 𝟘 then o else s (firstCross a fuel (step a z))

theorem bounded (a : Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙) (fuel : TreeN) (z : Q × Q)
    (hx : 𝟘 ≤ z.1) (hy : 𝟘 ≤ z.2) (hn : norm a z = 𝟙)
    (hf : z.1 ≤ natCast fuel * gap a) :
    TreeN.PathLE (firstCross a fuel z) fuel ∧ Crossing a z (firstCross a fuel z) := by
    induction fuel generalizing z with
    | nil =>
      change z.1 ≤ 𝟘 * gap a at hf
      rw [zero_mul] at hf
      have h := TOField.le_trans (decrease a z ha hb hx hy hn) hf
      have h0 := TOField.add_le_add_left (step a z).1 (TOField.le_of_lt (gap_pos a hb))
      rw [add_zero] at h0
      exact ⟨TreeN.zero_le _,hx,hy,TOField.le_trans h0 h,next_y a z ha hx hy⟩
    | cons i fuel ih =>
      cases i
      rcases TOField.le_or_lt (step a z).1 𝟘 with h | h
      · rw [firstCross,ite_eq_left h]
        exact ⟨TreeN.zero_le _,hx,hy,h,next_y a z ha hx hy⟩
      · rw [firstCross,ite_eq_right (fun he => TOField.not_lt_of_le he h)]
        have hh := TOField.le_trans (decrease a z ha hb hx hy hn) hf
        change (step a z).1 + gap a ≤ (𝟙 + natCast fuel) * gap a at hh
        rw [right_distrib,one_mul,add_comm (gap a)] at hh
        have hs := TOField.add_le_add_right (-gap a) hh
        rw [add_sub_cancel_right,add_sub_cancel_right] at hs
        obtain ⟨hbound,hcross⟩ := ih (step a z) (TOField.le_of_lt h) (next_y a z ha hx hy)
          ((norm_step a z).trans hn) hs
        refine ⟨TreeN.PathLE.succ_le _ _ hbound,?_⟩
        unfold Crossing at *
        rw [orbit_shift,orbit_shift] at hcross
        exact hcross

def quarterIndex (a : Q) : TreeN := firstCross a (archBound (inv (gap a))) (𝟙,𝟘)

theorem quarter_crossing (a : Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙) :
    TreeN.PathLE (quarterIndex a) (archBound (inv (gap a))) ∧ Crossing a (𝟙,𝟘) (quarterIndex a) := by
    unfold quarterIndex
    apply bounded a ha hb (archBound (inv (gap a))) (𝟙,𝟘)
    · exact TOField.le_of_lt TOField.zero_lt_one
    · exact TOField.le_refl _
    · unfold norm
      rw [one_mul,zero_mul,mul_zero,add_zero]
    · have h := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (gap_pos a hb)) (TOField.le_archBound (inv (gap a)))
      rw [mul_comm (inv (gap a)),mul_inv_cancel' (TOField.ne_of_lt (gap_pos a hb)).symm] at h
      exact h

theorem overshoot (a : Q) (z : Q × Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙)
    (hx : 𝟘 ≤ z.1) (hn : norm a z = 𝟙)
    (hc : (step a z).1 ≤ 𝟘) : (step a z).1 * (step a z).1 ≤ defect a := by
    have hd := TOField.le_trans (TOField.le_of_lt (gap_pos a hb)) (defect_bounds a ha (TOField.le_of_lt hb)).1
    have hh := TOField.add_le_add_right (-(defect a*z.2)) (TOField.mul_nonneg ha hx)
    rw [zero_add] at hh
    change -(defect a*z.2) ≤ (step a z).1 at hh
    have hi := TOField.neg_le_neg hh
    rw [neg_neg] at hi
    have hj := TOField.neg_le_neg hc
    rw [neg_zero] at hj
    have hk := TOField.mul_le_mul hj hi hj hi
    rw [neg_mul_neg] at hk
    have hq : defect a*(z.2*z.2) ≤ 𝟙 := by
      have h := TOField.add_le_add_right (defect a*(z.2*z.2)) (TOField.mul_nonneg hx hx)
      rw [zero_add] at h
      change defect a*(z.2*z.2) ≤ norm a z at h
      rw [hn] at h
      exact h
    have hl := TOField.mul_le_mul_of_nonneg_left hd hq
    rw [mul_one] at hl
    have id : (defect a*z.2)*(defect a*z.2) = defect a*(defect a*(z.2*z.2)) := by
      rw [mul_assoc, mul_left_comm z.2]
    rw [id] at hk
    exact TOField.le_trans hk hl

theorem quarter_endpoint (a : Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙) :
    let z := orbit a (s (quarterIndex a)) (𝟙,𝟘)
    z.1 ≤ 𝟘 ∧ 𝟘 ≤ z.2 ∧ norm a z = 𝟙 ∧ z.1*z.1 ≤ defect a := by
    let n := quarterIndex a
    have h := (quarter_crossing a ha hb).2
    have hn : norm a (𝟙,𝟘) = 𝟙 := by unfold norm; rw [one_mul,zero_mul,mul_zero,add_zero]
    refine ⟨h.2.2.1,h.2.2.2,(norm_orbit a (s n) (𝟙,𝟘)).trans hn,?_⟩
    exact overshoot a (orbit a n (𝟙,𝟘)) ha hb h.1 ((norm_orbit a n (𝟙,𝟘)).trans hn) h.2.2.1

end LocalStar.Rootless.RationalQuarterCrossing
