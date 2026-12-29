import RationalTargetCrossing
import RationalQuarterLift
import Rootless_Global.G0j40PinnedRealEnergyAlgebra

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RationalTargetLift
open RationalQuarterCrossing RationalTargetCrossing RationalQuarterLift PolyId
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem square_order (x y : F) (hy : 𝟘 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
    apply TreeR.le_of_not_lt
    intro he
    have hp := TreeR.lt_of_le_of_lt hy he
    have h1 := TreeR.mul_le_mul_of_nonneg_left hy (TreeR.le_of_lt he)
    rw [mul_comm y x] at h1
    have h2 := TreeR.mul_lt_mul_of_pos_left hp he
    exact TreeR.not_lt_of_le h (TreeR.lt_of_le_of_lt h1 h2)

theorem chord_bound (x y u v : F) (hx : 𝟘 ≤ u) (hu : u ≤ x) (hy : 𝟘 ≤ y) (hv : 𝟘 ≤ v)
    (hn : x*x+y*y = 𝟙) (ht : u*u+v*v = 𝟙) :
    (x + -u)*(x + -u)+(y + -v)*(y + -v) ≤ (x + -u)*(x + -u) + ((x + -u)+(x + -u)) := by
    have hx0 := TreeR.le_trans hx hu
    have h1 := TreeR.mul_le_mul_of_nonneg_left hx hu
    rw [mul_comm u x] at h1
    have h2 := TreeR.mul_le_mul_of_nonneg_left hx0 hu
    have hxu := TreeR.le_trans h1 h2
    have hxy := TreeR.add_le_add_right (y*y) hxu
    rw [hn,← ht] at hxy
    have hyv : y*y ≤ v*v := by
      have hh := TreeR.add_le_add_left (-(u*u)) hxy
      rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at hh
      exact hh
    have h3 := square_order y v hv hyv
    have gx := TreeR.add_le_add_right (-u) hu
    rw [add_neg_cancel] at gx
    have gy := TreeR.add_le_add_right (-y) h3
    rw [add_neg_cancel] at gy
    have hyy := TreeR.add_le_add_left v (TreeR.le_trans (TreeR.neg_le_neg hy) hy)
    have hdiff := TreeR.mul_le_mul_of_nonneg_left gy hyy
    have hcalc : (y + -v)*(y + -v) = (v + -y)*(v + -y) := by
      let Y := PE.var o
      let V := PE.var (s o)
      exact polyCheck_sound (ρ := lookup [y,v]) (show polyCheck ((Y + -V)*(Y + -V)) ((V + -Y)*(V + -Y)) = true from by decide +kernel)
    rw [hcalc]
    have hprod : (v + -y)*(v+y) = v*v + -(y*y) := by
      let Y := PE.var o
      let V := PE.var (s o)
      exact polyCheck_sound (ρ := lookup [y,v]) (show polyCheck ((V + -Y)*(V+Y)) (V*V + -(Y*Y)) = true from by decide +kernel)
    rw [hprod] at hdiff
    have he : v*v + -(y*y) = x*x + -(u*u) := by
      have h := congrArg (fun r : F => -(u*u) + r + -(y*y)) (ht.trans hn.symm)
      rw [← add_assoc,← add_assoc,neg_add_cancel,zero_add,add_assoc,add_neg_cancel,add_zero] at h
      exact h.trans (add_comm _ _)
    rw [he] at hdiff
    have hx1 : x ≤ 𝟙 := square_order x 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one) (by
      have h := TreeR.add_le_add_left (x*x) (omegaReal_square_nonneg y)
      rw [add_zero,hn] at h
      rw [mul_one]
      exact h)
    have hu1 := TreeR.le_trans hu hx1
    have hxplus := TreeR.add_le_add hx1 hu1
    have hfactor := TreeR.mul_le_mul_of_nonneg_left gx hxplus
    have hR : (x + -u)*(𝟙+𝟙) = (x + -u)+(x + -u) := by
      rw [left_distrib,mul_one]
    rw [hR] at hfactor
    have hprod2 : (x + -u)*(x+u) = x*x + -(u*u) := by
      let X := PE.var o
      let U := PE.var (s o)
      exact polyCheck_sound (ρ := lookup [x,u]) (show polyCheck ((X + -U)*(X+U)) (X*X + -(U*U)) = true from by decide +kernel)
    rw [hprod2] at hfactor
    exact TreeR.add_le_add_left _ (TreeR.le_trans hdiff hfactor)

theorem target_norm_error (a t : QStar) (b v : F) (ha : 𝟘 ≤ a) (hb : a < 𝟙)
    (ht : 𝟘 ≤ t) (ht1 : t ≤ 𝟙) (hpos : 𝟘 ≤ b) (hs : b*b = ofQ (defect a))
    (hv : 𝟘 ≤ v) (hn : ofQ t*ofQ t+v*v = 𝟙) :
    let z := lift b (orbit a (index a t) (𝟙,𝟘))
    let g := z.1 + -ofQ t
    g*g + (z.2 + -v)*(z.2 + -v) ≤ ofQ (gap a+gap a) + (g+g) := by
    dsimp only
    let w := orbit a (index a t) (𝟙,𝟘)
    have hc := (target_crossing a t ha hb ht ht1).2
    have hw : norm a w = 𝟙 := by
      unfold w
      rw [norm_orbit]
      unfold norm
      rw [one_mul,zero_mul,mul_zero,add_zero]
    have h1 := chord_bound (lift b w).1 (lift b w).2 (ofQ t) v
      (TreeR.ofQ_le_ofQ ht) (TreeR.ofQ_le_ofQ hc.1)
      (by change 𝟘 ≤ b*ofQ w.2
          have h := TreeR.mul_le_mul_of_nonneg_left hpos (TreeR.ofQ_le_ofQ hc.2.1)
          rw [ofQ_zero,mul_zero] at h; exact h)
      hv (by rw [lift_norm a b hs,hw,ofQ_one]) hn
    have hg := TreeR.ofQ_le_ofQ (target_gap_sq a t ha hb ht ht1)
    rw [ofQ_mul,ofQ_add,ofQ_neg] at hg
    exact TreeR.le_trans h1 (TreeR.add_le_add hg (TreeR.le_refl _))

end LocalStar.Rootless.RationalTargetLift
