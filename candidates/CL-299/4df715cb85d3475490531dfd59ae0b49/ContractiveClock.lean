import NativeClockFilter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NativeClockFilter CNNA.ClockReadoutBound CNNA.ClockAxis CNNA.ModeClock CNNA.PaperFNativeSampling
namespace CNNA.ContractiveClock

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "half" => c109Half

def defect (x : F) : F := 𝟙+ -x
def polish (x : F) : F := x+half*x*defect (x*x)
def ratio (e : F) : F := defect (half*e)

theorem defect_nonneg {x : F} (h : x ≤ 𝟙) : 𝟘 ≤ defect x := by
    have hh := TreeR.add_le_add_right (-x) h
    rwa [add_neg_cancel] at hh

theorem le_one_of_defect {x : F} (h : 𝟘 ≤ defect x) : x ≤ 𝟙 := by
    have hh := TreeR.add_le_add_right x h
    rwa [zero_add,defect,add_assoc,neg_add_cancel,add_zero] at hh

theorem defect_antitone {x y : F} (h : x ≤ y) : defect y ≤ defect x := by
    have hh := TreeR.add_le_add_right (-x+ -y) h
    rw [← add_assoc,add_neg_cancel,zero_add,add_comm (-x) (-y),← add_assoc,add_neg_cancel,zero_add] at hh
    exact TreeR.add_le_add_left 𝟙 hh

theorem polish_ge (x : F) (hx : 𝟘 ≤ x) (hu : x ≤ 𝟙) : x ≤ polish x := by
    have h := TreeR.mul_le_mul_of_nonneg_left hx hu
    rw [mul_one] at h
    have h' := defect_nonneg (TreeR.le_trans h hu)
    have hh := TreeR.add_le_add_left x
      (c109_mul_nonneg (c109_mul_nonneg (TreeR.le_of_lt c109_half_pos) hx) h')
    rwa [add_zero] at hh

theorem defect_factor (x : F) : defect (polish x) =
        defect x*defect (half*x*(𝟙+x)) := by
    let X := PE.var o
    let A := PE.var (s o)
    exact polyCheck_sound (lookup [x,half]) (show polyCheck
       (PE.one+ -(X+A*X*(PE.one+ -(X*X))))
       ((PE.one+ -X)*(PE.one+ -(A*X*(PE.one+X)))) = true from by decide +kernel)

theorem factor_cap (x : F) (hx : 𝟘 ≤ x) (hu : x ≤ 𝟙) :
        half*x*(𝟙+x) ≤ 𝟙 := by
    have h1 := TreeR.add_le_add_left 𝟙 hu
    have h0 := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) hx
    have h2 := TreeR.mul_le_mul_of_nonneg_left h0 hu
    rw [mul_one,mul_comm (𝟙+x) x] at h2
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (TreeR.le_trans h2 h1)
    have hhalf : half*(𝟙+𝟙) = (𝟙 : F) := by rw [left_distrib,mul_one,c109_half_double]
    rwa [← mul_assoc,hhalf] at hh

theorem polish_le_one (x : F) (hx : 𝟘 ≤ x) (hu : x ≤ 𝟙) : polish x ≤ 𝟙 := by
    apply le_one_of_defect
    rw [defect_factor]
    exact c109_mul_nonneg (defect_nonneg hu) (defect_nonneg (factor_cap x hx hu))

theorem one_step (e x : F) (he : 𝟘 ≤ e) (hex : e ≤ x) (hx : x ≤ 𝟙) :
        defect (polish x) ≤ ratio e*defect x := by
    have h0 := TreeR.le_trans he hex
    have h1 := TreeR.add_le_add_left 𝟙 h0
    rw [add_zero] at h1
    have h2 := TreeR.mul_le_mul_of_nonneg_left h0 h1
    rw [mul_one] at h2
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (TreeR.le_trans hex h2)
    rw [← mul_assoc] at hh
    have h := TreeR.mul_le_mul_of_nonneg_left (defect_nonneg hx) (defect_antitone hh)
    rw [defect_factor,ratio,mul_comm (defect (half*e))]
    exact h

def gain (e : F) : TreeN → F
    | [] => e
    | _::n => polish (gain e n)

theorem gain_interval (e : F) (he : 𝟘 ≤ e) (hu : e ≤ 𝟙) (n : TreeN) :
        e ≤ gain e n ∧ gain e n ≤ 𝟙 := by
    induction n with
    | nil => exact ⟨TreeR.le_refl _,hu⟩
    | cons c n ih =>
      have h0 := TreeR.le_trans he ih.1
      exact ⟨TreeR.le_trans ih.1 (polish_ge _ h0 ih.2),polish_le_one _ h0 ih.2⟩

theorem ratio_nonneg (e : F) (he : 𝟘 ≤ e) (hu : e ≤ 𝟙) : 𝟘 ≤ ratio e := by
    have h1 := TreeR.add_le_add_left 𝟙 he
    rw [add_zero] at h1
    have h2 := TreeR.mul_le_mul_of_nonneg_left he h1
    rw [mul_one] at h2
    apply defect_nonneg
    have h3 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h2
    rw [← mul_assoc] at h3
    exact TreeR.le_trans h3 (factor_cap _ he hu)

theorem geometric_defect (e : F) (he : 𝟘 ≤ e) (hu : e ≤ 𝟙) (n : TreeN) :
        defect (gain e n) ≤ power (ratio e) n*defect e := by
    induction n with
    | nil =>
      change defect e ≤ 𝟙*defect e
      rw [one_mul]
      exact TreeR.le_refl _
    | cons c n ih =>
      have hh := gain_interval e he hu n
      have h := TreeR.mul_le_mul_of_nonneg_left (ratio_nonneg e he hu) ih
      rw [← mul_assoc] at h
      exact TreeR.le_trans (one_step e _ he hh.1 hh.2) h

def polyFactor (t : F) : TreeN → F
    | [] => 𝟙
    | _::n => let f := polyFactor t n
              f+half*f*defect (t*(f*f))

theorem gain_poly (e : F) (n : TreeN) : gain e n = e*polyFactor (e*e) n := by
    induction n with
    | nil =>
      change e = e*𝟙
      rw [mul_one]
    | cons c n ih =>
      cases c
      change polish (gain e n) =
        e*(polyFactor (e*e) n+half*polyFactor (e*e) n*defect ((e*e)*(polyFactor (e*e) n*polyFactor (e*e) n)))
      rw [ih]
      let X := PE.var o
      let A := PE.var (s o)
      let P := PE.var (s (s o))
      exact polyCheck_sound (lookup [e,half,polyFactor (e*e) n]) (show polyCheck
        (X*P+A*(X*P)*(PE.one+ -((X*P)*(X*P))))
        (X*(P+A*P*(PE.one+ -((X*X)*(P*P))))) = true from by decide +kernel)

theorem native_clock_filter_error (e m ideal : F) (he : 𝟘 < e) (hu : e ≤ 𝟙)
        (hm : 𝟘 ≤ m) (hmi : m ≤ e) (hi : e*ideal=m) (n : TreeN) :
        let r := m*polyFactor (e*e) n
        let err := power (ratio e) n*defect e
        m ≤ r ∧ r ≤ ideal ∧ ideal ≤ r+err := by
    dsimp only
    have hb := gain_interval e (TreeR.le_of_lt he) hu n
    rw [gain_poly] at hb
    have h1 : (𝟙 : F) ≤ polyFactor (e*e) n := by
      apply cancel_scale he
      rw [mul_one]
      exact hb.1
    have h2 := TreeR.mul_le_mul_of_nonneg_left hm h1
    rw [mul_one] at h2
    have h3 := TreeR.mul_le_mul_of_nonneg_left hm hb.2
    rw [mul_one,← mul_assoc,mul_comm m e,mul_assoc] at h3
    have h3' : m*polyFactor (e*e) n ≤ ideal :=
      cancel_scale he (calc
        e*(m*polyFactor (e*e) n) ≤ m := h3
        _ = e*ideal := hi.symm)
    have h4 := geometric_defect e (TreeR.le_of_lt he) hu n
    rw [gain_poly] at h4
    let er := power (ratio e) n*defect e
    have her : 𝟘 ≤ er := c109_mul_nonneg (power_nonnegative _ (ratio_nonneg e (TreeR.le_of_lt he) hu) _) (defect_nonneg hu)
    have hh := TreeR.mul_le_mul_of_nonneg_left hm h4
    have hx := TreeR.le_trans hh (by
      have h := TreeR.mul_le_mul_of_nonneg_left her hmi
      rw [mul_comm er m,mul_comm er e] at h
      exact h)
    have hid : m*defect (e*polyFactor (e*e) n) = e*ideal + -(e*(m*polyFactor (e*e) n)) := by
      rw [defect,left_distrib,mul_one,mul_neg,← mul_assoc m e,mul_comm m e,mul_assoc,hi]
    rw [hid] at hx
    have hz := TreeR.add_le_add_right (e*(m*polyFactor (e*e) n)) hx
    rw [add_assoc,neg_add_cancel,add_zero,add_comm (e*er),← left_distrib] at hz
    exact ⟨h2,h3',cancel_scale he hz⟩

end CNNA.ContractiveClock
