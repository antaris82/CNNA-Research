import Phase3_0187.GenesisDRPPortInverse
import LocalStar.BarycentricRealFlow

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless
open LocalStar.SComplex

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

theorem ff_foil_interface_two_errors (b m t e d : F)
    (hb : absR (b + -m) ≤ e) (ht : absR (m + -t) ≤ d) :
    absR (b + -t) ≤ e+d :=
    TreeR.le_trans (absR_sub_triangle b m t) (TreeR.add_le_add hb ht)

theorem ff_foil_separated_interval (x y b t e d : F)
    (hx : absR (x + -b) ≤ e) (hy : absR (y + -t) ≤ d)
    (hgap : e+b+d < t) : x < y := by
    have h₀ : x ≤ e+b := le_of_absR_sub_le hx
    have h₁ : t ≤ d+y := ge_of_absR_sub_le hy
    have h₂ : x+d < y+d := by
        rw [add_comm y d]
        exact TreeR.lt_of_lt_of_le
            (TreeR.lt_of_le_of_lt (TreeR.add_le_add_right d h₀) hgap) h₁
    show TreeR.RPos (y + -x)
    change TreeR.RPos (y+d + -(x+d)) at h₂
    rw [add_sub_add_right] at h₂
    exact h₂

def ffFoilTilt (e a b : F) : F := (𝟙 + -e)*(a*a)+(𝟙+e)*(b*b)

private def fx₀ : PE := PE.var o
private def fx₁ : PE := PE.var (s o)
private def fx₂ : PE := PE.var (s (s o))
private theorem foil_tilt_cert :
    polyCheck ((PE.one + -fx₀)*(fx₁*fx₁)+(PE.one+fx₀)*(fx₂*fx₂))
        ((PE.one + -fx₀)*(fx₁*fx₁+fx₂*fx₂)+(fx₀+fx₀)*(fx₂*fx₂)) = true := by decide +kernel

theorem ff_foil_tilt_identity (e a b : F) (hu : a*a+b*b = 𝟙) :
    ffFoilTilt e a b = (𝟙 + -e)+(e+e)*(b*b) := by
    have hh : ffFoilTilt e a b = (𝟙 + -e)*(a*a+b*b)+(e+e)*(b*b) :=
        polyCheck_sound (ρ := lookup [e,a,b]) foil_tilt_cert
    rw [hh,hu,mul_one]

theorem ff_foil_tilt_lower (e a b : F) (he : 𝟘 ≤ e) (hu : a*a+b*b = 𝟙) :
    𝟙 + -e ≤ ffFoilTilt e a b := by
    rw [ff_foil_tilt_identity e a b hu]
    have he₂ := TreeR.add_le_add he he
    rw [zero_add] at he₂
    have hn := TreeR.mul_le_mul_of_nonneg_left he₂ (omegaReal_square_nonneg b)
    rw [mul_zero] at hn
    have hh := TreeR.add_le_add_left (𝟙 + -e) hn
    rw [add_zero] at hh
    exact hh

theorem ff_foil_tilt_approx_bound (e a b η : F) (hu : a*a+b*b = 𝟙)
    (h : ffFoilTilt e a b ≤ (𝟙 + -e)+η) : (e+e)*(b*b) ≤ η := by
    rw [ff_foil_tilt_identity e a b hu] at h
    have hh : (𝟙 + -e)+(e+e)*(b*b) + -(𝟙 + -e) ≤ η :=
        real_sub_le_of_le_add (by rw [add_comm η]; exact h)
    rw [add_comm (𝟙 + -e) ((e+e)*(b*b)),add_assoc,add_neg_cancel,add_zero] at hh
    exact hh

theorem ff_foil_tilt_exact_dark (e a b : F) (he : e+e ≠ 𝟘) (hu : a*a+b*b = 𝟙)
    (h : ffFoilTilt e a b = 𝟙 + -e) : b = 𝟘 := by
    have hz : (e+e)*(b*b) = 𝟘 := by
        apply add_left_cancel (a := 𝟙 + -e)
        rw [add_zero,← ff_foil_tilt_identity e a b hu]
        exact h
    apply TreeR.eq_of_not_not_eq
    intro hn
    exact TreeR.mul_ne_zero' he (TreeR.mul_ne_zero' hn hn) hz

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_interface_two_errors
#print axioms LocalStar.Rootless.ff_foil_separated_interval
#print axioms LocalStar.Rootless.ff_foil_tilt_identity
#print axioms LocalStar.Rootless.ff_foil_tilt_lower
#print axioms LocalStar.Rootless.ff_foil_tilt_approx_bound
#print axioms LocalStar.Rootless.ff_foil_tilt_exact_dark
