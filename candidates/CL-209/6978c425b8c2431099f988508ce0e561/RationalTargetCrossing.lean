import RationalQuarterCrossing
import Foundation.Algebra

open CSR CRing TField TOField
namespace LocalStar.Rootless.RationalTargetCrossing
open RationalQuarterCrossing PolyId

local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def CrossingAt (a t : Q) (z : Q × Q) (n : TreeN) : Prop :=
    t ≤ (orbit a n z).1 ∧ 𝟘 ≤ (orbit a n z).2 ∧
    (orbit a (s n) z).1 ≤ t ∧ 𝟘 ≤ (orbit a (s n) z).2

def firstBelow (a t : Q) : TreeN → Q × Q → TreeN
    | [], _ => o
    | _::fuel, z => if (step a z).1 ≤ t then o else s (firstBelow a t fuel (step a z))

theorem bounded (a t : Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙) (ht : 𝟘 ≤ t)
    (fuel : TreeN) (z : Q × Q) (hx : t ≤ z.1) (hy : 𝟘 ≤ z.2)
    (hn : norm a z = 𝟙) (hf : z.1 ≤ natCast fuel * gap a) :
    TreeN.PathLE (firstBelow a t fuel z) fuel ∧ CrossingAt a t z (firstBelow a t fuel z) := by
    have hx0 := TOField.le_trans ht hx
    induction fuel generalizing z with
    | nil =>
      change z.1 ≤ 𝟘 * gap a at hf
      rw [zero_mul] at hf
      have h := TOField.le_trans (decrease a z ha hb hx0 hy hn) hf
      have h0 := TOField.add_le_add_left (step a z).1 (TOField.le_of_lt (gap_pos a hb))
      rw [add_zero] at h0
      exact ⟨TreeN.zero_le _,hx,hy,TOField.le_trans (TOField.le_trans h0 h) ht,next_y a z ha hx0 hy⟩
    | cons i fuel ih =>
      cases i
      rcases TOField.le_or_lt (step a z).1 t with h | h
      · rw [firstBelow,ite_eq_left h]
        exact ⟨TreeN.zero_le _,hx,hy,h,next_y a z ha hx0 hy⟩
      · rw [firstBelow,ite_eq_right (fun he => TOField.not_lt_of_le he h)]
        have hh := TOField.le_trans (decrease a z ha hb hx0 hy hn) hf
        change (step a z).1 + gap a ≤ (𝟙 + natCast fuel) * gap a at hh
        rw [right_distrib,one_mul,add_comm (gap a)] at hh
        have hs := TOField.add_le_add_right (-gap a) hh
        rw [add_sub_cancel_right,add_sub_cancel_right] at hs
        obtain ⟨hbound,hcross⟩ := ih (step a z) (TOField.le_of_lt h)
          (next_y a z ha hx0 hy) ((norm_step a z).trans hn) hs
          (TOField.le_trans ht (TOField.le_of_lt h))
        refine ⟨TreeN.PathLE.succ_le _ _ hbound,?_⟩
        unfold CrossingAt at *
        rw [orbit_shift,orbit_shift] at hcross
        exact hcross

def index (a t : Q) : TreeN := firstBelow a t (archBound (inv (gap a))) (𝟙,𝟘)

theorem target_crossing (a t : Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙) (ht : 𝟘 ≤ t) (ht1 : t ≤ 𝟙) :
    TreeN.PathLE (index a t) (archBound (inv (gap a))) ∧ CrossingAt a t (𝟙,𝟘) (index a t) := by
    unfold index
    apply bounded a t ha hb ht (archBound (inv (gap a))) (𝟙,𝟘) ht1 (TOField.le_refl _)
    · unfold norm
      rw [one_mul,zero_mul,mul_zero,add_zero]
    · have h := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (gap_pos a hb))
        (TOField.le_archBound (inv (gap a)))
      rw [mul_comm (inv (gap a)),mul_inv_cancel' (TOField.ne_of_lt (gap_pos a hb)).symm] at h
      exact h

theorem chord_step (a : Q) (z : Q × Q) :
    (z.1 + -(step a z).1)*(z.1 + -(step a z).1) +
      defect a*((z.2 + -(step a z).2)*(z.2 + -(step a z).2)) =
      (gap a+gap a)*norm a z := by
    unfold step defect gap norm
    let W := PE.var o
    let X := PE.var (s o)
    let Y := PE.var (s (s o))
    let D := PE.one + -(W*W)
    let G := PE.one + -W
    let P := X + -(W*X + -(D*Y))
    let T := Y + -(X+W*Y)
    have h : polyCheck (P*P + D*(T*T)) ((G+G)*(X*X+D*(Y*Y))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,z.1,z.2]) h

theorem target_gap_sq (a t : Q) (ha : 𝟘 ≤ a) (hb : a < 𝟙) (ht : 𝟘 ≤ t) (ht1 : t ≤ 𝟙) :
    let z := orbit a (index a t) (𝟙,𝟘)
    (z.1 + -t)*(z.1 + -t) ≤ gap a+gap a := by
    let z := orbit a (index a t) (𝟙,𝟘)
    have hc := (target_crossing a t ha hb ht ht1).2
    have h1 : t ≤ z.1 := hc.1
    have h2 : (step a z).1 ≤ t := hc.2.2.1
    have h3 := TOField.add_le_add_right (-t) h1
    rw [add_neg_cancel] at h3
    have h4 := TOField.add_le_add_left z.1 (TOField.neg_le_neg h2)
    have hh := TOField.mul_le_mul h3 h4 h3 h4
    have hn : norm a z = 𝟙 := by
      unfold z
      rw [norm_orbit]
      unfold norm
      rw [one_mul,zero_mul,mul_zero,add_zero]
    have hd := TOField.le_trans (TOField.le_of_lt (gap_pos a hb)) (defect_bounds a ha (TOField.le_of_lt hb)).1
    have hs := TOField.mul_nonneg hd (LocalStar.mul_self_nonneg (z.2 + -(step a z).2))
    have hg := TOField.add_le_add_left ((z.1 + -(step a z).1)*(z.1 + -(step a z).1)) hs
    rw [add_zero,chord_step,hn,mul_one] at hg
    exact TOField.le_trans hh hg

end LocalStar.Rootless.RationalTargetCrossing
