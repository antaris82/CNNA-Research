import Phase3_0250.CL160NativeClosedReturn

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
namespace CNNA.ClosedReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "dbl" => ((𝟙 : F)+𝟙)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem floor_nn {x y : F} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x*y := by
    have h := TreeR.mul_le_mul_of_nonneg_left hx hy
    rw [mul_zero] at h
    exact h

private theorem two_step_poly (a q d r : F) (h : q*q+a = 𝟙) :
    let t := q*(a*d+ -(q*r))
    let l := q*r+ -((a+a)*d)
    dbl*((q*d)*(q*d)+t*t) =
      (q*q)*(q*q)*(d*d+r*r) + ((q*q)*(l*l) + (q*q)*(q*q)*((𝟙+(a+a))*(d*d))) := by
    let i := PE.var o
    let j := PE.var (s o)
    let u := PE.var (s (s o))
    let v := PE.var (s (s (s o)))
    let z := PE.one+PE.one
    let t := j*(i*u+ -(j*v))
    let l := j*v+ -((i+i)*u)
    have hc := polyCheck_sound (lookup [a,q,d,r]) (show polyCheck
        (z*((j*u)*(j*u)+t*t))
        ((j*j)*(j*j)*(u*u+v*v) + ((j*j)*(l*l) + (j*j)*(j*j)*((PE.one+(i+i))*(u*u))) +
        (z*(j*j)*(u*u)*(PE.one+i))*(PE.one+ -(j*j+i))) = true from by decide +kernel)
    change dbl*((q*d)*(q*d)+(q*(a*d+ -(q*r)))*(q*(a*d+ -(q*r)))) =
        (q*q)*(q*q)*(d*d+r*r) + ((q*q)*((q*r+ -((a+a)*d))*(q*r+ -((a+a)*d))) +
        (q*q)*(q*q)*((𝟙+(a+a))*(d*d))) + (dbl*(q*q)*(d*d)*(𝟙+a))*(𝟙+ -(q*q+a)) at hc
    rw [h,add_neg_cancel,mul_zero,add_zero] at hc
    exact hc

variable (p : N) (c : Ports) (b : TreeN)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "T" => round p c b

theorem drive_record_energy (z : V p) :
    drive p c b z * drive p c b z + record p c (T z) * record p c (T z) =
    activeEnergy p c z := by
    rw [(round_reads p c b z).1]
    exact phase_energy b (bank p c z) (record p c z)

theorem active_floor_identity (z : V p) (hz : slot p c z = 𝟘) :
    activeEnergy p c (T z) = (a*a)*activeEnergy p c z +
      (q*record p c (T z))*(q*record p c (T z)) := by
    have hu := (round_reads p c b z).2.2
    rw [hz,mul_zero,neg_zero,add_zero] at hu
    rw [← drive_record_energy p c b z,activeEnergy,hu,left_distrib,
        mul_mul_mul_comm a _ a _,mul_mul_mul_comm q _ q _,add_assoc,
        ← right_distrib,add_comm (a*a) (q*q),cl104_beta_sq,one_mul]

theorem active_floor (z : V p) (hz : slot p c z = 𝟘) :
    (a*a)*activeEnergy p c z ≤ activeEnergy p c (T z) := by
    have h := TreeR.add_le_add_left ((a*a)*activeEnergy p c z)
        (c109_mul_self_nonneg (q*record p c (T z)))
    rw [add_zero,← active_floor_identity p c b z hz] at h
    exact h

theorem active_always_pos (z : V p) (hz : clean p c z) (hp : 𝟘 < activeEnergy p c z)
    (n : TreeN) : 𝟘 < activeEnergy p c (UnaryPath.iterate T n z) := by
    induction n with
    | nil => exact hp
    | cons j n ih =>
        cases j
        have ha := native_outlet_amplitude_pos b
        exact TreeR.lt_of_lt_of_le (TreeR.mul_pos (TreeR.mul_pos ha ha) ih)
            (active_floor p c b _ (clean_orbit p c b z hz n).1)

theorem two_step_identity (z : V p) (hz : slot p c z = 𝟘) (hw : slot p c (T z) = 𝟘) :
    let x := fresh p c (T z)
    let y := fresh p c (T (T z))
    let d := drive p c b z
    let l := q*record p c (T z)+ -((a*a+a*a)*d)
    dbl*(x*x+y*y) =
      (q*q)*(q*q)*activeEnergy p c z + ((q*q)*(l*l) + (q*q)*(q*q)*((𝟙+(a*a+a*a))*(d*d))) := by
    dsimp only
    have e₁ := (round_reads p c b z).2.1
    have e₂ := (round_reads p c b (T z)).2.1
    have hu := (round_reads p c b z).2.2
    rw [hz,mul_zero,add_zero] at e₁
    rw [hz,mul_zero,neg_zero,add_zero] at hu
    rw [hw,mul_zero,add_zero,drive,hu,← mul_assoc] at e₂
    rw [e₁,e₂,← drive_record_energy p c b z]
    exact two_step_poly (a*a) q (drive p c b z) (record p c (T z)) (cl104_beta_sq b)

theorem two_step_floor (z : V p) (hz : slot p c z = 𝟘) (hw : slot p c (T z) = 𝟘) :
    let x := fresh p c (T z)
    let y := fresh p c (T (T z))
    (q*q)*(q*q)*activeEnergy p c z ≤ dbl*(x*x+y*y) := by
    let d := drive p c b z
    let l := q*record p c (T z)+ -((a*a+a*a)*d)
    have hq := c109_mul_self_nonneg q
    have ha := c109_mul_self_nonneg a
    have hc := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (c109_add_nonneg ha ha)
    have hv := c109_add_nonneg (floor_nn hq (c109_mul_self_nonneg l))
        (floor_nn (c109_mul_self_nonneg (q*q)) (floor_nn hc (c109_mul_self_nonneg d)))
    have hh := TreeR.add_le_add_left ((q*q)*(q*q)*activeEnergy p c z) hv
    rw [add_zero] at hh
    dsimp only
    rw [two_step_identity p c b z hz hw]
    exact hh

theorem orbit_two_step_floor (z : V p) (hz : clean p c z) (n : TreeN) :
    let x := fresh p c (UnaryPath.iterate T (s n) z)
    let y := fresh p c (UnaryPath.iterate T (s (s n)) z)
    (q*q)*(q*q)*activeEnergy p c (UnaryPath.iterate T n z) ≤ dbl*(x*x+y*y) :=
    two_step_floor p c b _ (clean_orbit p c b z hz n).1 (clean_orbit p c b z hz (s n)).1

theorem orbit_two_step_pos (z : V p) (hz : clean p c z) (hp : 𝟘 < activeEnergy p c z)
    (n : TreeN) :
    let x := fresh p c (UnaryPath.iterate T (s n) z)
    let y := fresh p c (UnaryPath.iterate T (s (s n)) z)
    𝟘 < x*x+y*y := by
    have hq : 𝟘 < q*q := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have h := TreeR.lt_of_lt_of_le
        (TreeR.mul_pos (TreeR.mul_pos hq hq) (active_always_pos p c b z hz hp n))
        (orbit_two_step_floor p c b z hz n)
    have ht := TreeR.mul_pos c109_half_pos h
    rw [← mul_assoc,left_distrib c109Half,mul_one,c109_half_double,one_mul] at ht
    exact ht

theorem orbit_two_step_signal (z : V p) (hz : clean p c z) (hp : 𝟘 < activeEnergy p c z)
    (n : TreeN) :
    let x := fresh p c (UnaryPath.iterate T (s n) z)
    let y := fresh p c (UnaryPath.iterate T (s (s n)) z)
    𝟘 < x*x ∨ 𝟘 < y*y := by
    let x := fresh p c (UnaryPath.iterate T (s n) z)
    let y := fresh p c (UnaryPath.iterate T (s (s n)) z)
    have h : 𝟘 < x*x+y*y := orbit_two_step_pos p c b z hz hp n
    rcases TreeR.lt_cotrans (x*x) h with hx | hy
    · exact Or.inl hx
    · have ht := TreeR.add_lt_add_right (-(x*x)) hy
      rw [add_neg_cancel,add_comm (x*x) (y*y),add_assoc,add_neg_cancel,add_zero] at ht
      exact Or.inr ht

end CNNA.ClosedReturn
