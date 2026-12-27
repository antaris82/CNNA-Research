import FundedTail

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ClosedReturn CNNA.SixArm
open CNNA.Radiative.DonorReload

namespace CNNA.FundedRead

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
variable (p : N) (c : Site) (b : TreeN)
local notation "H" => Radiative.DonorReload.next p c b
local notation "U" => Radiative.DonorReload.run p c b
local notation "G" => Radiative.step p c b
local notation "C" => Radiative.contact p c
local notation "I" => slot p c.toPorts
local notation "K" => bank p c.toPorts
local notation "Y" => record p c.toPorts
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
set_option maxHeartbeats 280000
set_option maxRecDepth 8192

local notation "f" => signal p c b
local notation "t" => traceCoeff b
local notation "Z" => tap p c
local notation "X" => start p c b
local notation "X₁" => H X
local notation "X₂" => H X₁
local notation "X₃" => H X₂
local notation "w" => (q*q)
local notation "r" => tailRead p c b

def area (x y z : F) : F := y*y + -(x*z)
def gapArea (n : TreeN) : F := area (r n) (r (s n)) (r (s (s n)))
local notation "D" => gapArea p c b

private theorem move (x y z : F) (h : x = y+ -z) : z = y+ -x := by
    rw [h,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem next_sample (n : TreeN) : r (s (s n)) = t*r (s n) + -(a*r n) :=
    move _ _ _ (oscillator p c b n)

theorem area_step (n : TreeN) : D (s n) = a*D n := by
    unfold gapArea area
    rw [next_sample p c b (s n),next_sample p c b n]
    let u := PE.var o
    let l := PE.var (s o)
    let x := PE.var (s (s o))
    let y := PE.var (s (s (s o)))
    let z := l*y+ -(u*x)
    exact fast_sound (lookup [a,t,r n,r (s n)]) (show fastCheck
        (z*z + -(y*(l*z+ -(u*y)))) (u*(y*y+ -(x*z))) = true from by decide +kernel)

theorem first_sample : r o = w*(w*w) := by
    rw [tailRead,run_succ,run_succ,run_succ,run_zero,third_value]

theorem start_relation :
    (𝟙+a)*(t*r o + -r (s o)) = r o := by
    have hl := response_law p c b X₂ (inputs p c b).2.2
        (show I (H X₃) = 𝟘 by
            have hz := inlet_tail p c b (s o)
            rw [run_succ,run_succ,run_succ,run_succ,run_zero] at hz
            exact hz)
    have h₀ : r o = f X₃ := by rw [tailRead,run_succ,run_succ,run_succ,run_zero]
    have h₁ : r (s o) = f (H X₃) := by rw [tailRead,run_succ,run_succ,run_succ,run_succ,run_zero]
    have hq : w = 𝟙+ -(a*a) := by rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    rw [h₀,h₁,← hl,(inputs p c b).2.1,neg_neg,second_value,third_value,hq]
    let u := PE.var o
    let v := PE.one + -(u*u)
    exact fast_sound (lookup [a]) (show fastCheck
        ((PE.one+u)*(u*(-(u*(PE.one+v)+v*v))+PE.one)) (v*(v*v)) = true from by decide +kernel)

private theorem area_poly (u x y : F) :
    let l := u*(𝟙+u)
    let d := l*x+ -y
    area x y (l*y+ -(u*x)) = d*d+u*x*(x+ -((𝟙+u)*d)) := by
    let z := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := z*(PE.one+z)
    let d := l*j+ -k
    exact fast_sound (lookup [u,x,y]) (show fastCheck
        (k*k+ -(j*(l*k+ -(z*j)))) (d*d+z*j*(j+ -((PE.one+z)*d))) = true from by decide +kernel)

theorem area_initial : D o = square (t*r o + -r (s o)) := by
    rw [gapArea,next_sample]
    unfold traceCoeff
    rw [area_poly]
    have h := start_relation p c b
    unfold traceCoeff at h
    rw [h,add_neg_cancel,mul_zero,add_zero]
    rfl

theorem area_ne (n : TreeN) : D n ≠ 𝟘 := by
    induction n with
    | nil =>
        have hx : r o ≠ 𝟘 := by
            rw [first_sample]
            have hw := (beta_interval b).1
            have hp := TreeR.mul_pos hw (TreeR.mul_pos hw hw)
            intro he
            rw [he] at hp
            exact TreeR.lt_irrefl _ hp
        have hd : t*r o + -r (s o) ≠ 𝟘 := by
            intro he
            have hh := start_relation p c b
            rw [he,mul_zero] at hh
            exact hx hh.symm
        change D o ≠ 𝟘
        rw [area_initial,square]
        exact fun h => hd (TreeR.eq_zero_of_mul_eq_zero_of_ne hd h)
    | cons h n ih =>
        cases h
        have ha : a ≠ 𝟘 := by
            intro he
            have hp := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
            rw [he] at hp
            exact TreeR.lt_irrefl _ hp
        change D (s n) ≠ 𝟘
        rw [area_step]
        exact fun h => ih (TreeR.eq_zero_of_mul_eq_zero_of_ne ha h)

theorem unique_rate (n : TreeN) (u : F) :
    D (s n) = u*D n ↔ u = a := by
    rw [area_step]
    constructor
    · intro h
      rw [mul_comm a,mul_comm u] at h
      exact (TreeR.mul_left_cancel_of_ne (area_ne p c b n) h).symm
    · intro h
      rw [h]

theorem stored_tail (n j : TreeN) :
    Z (U X (s (s (s (s n)))+j)) j = r n :=
    permanent p c b X (s (s (s n))) j

theorem stored_calibration (n j : TreeN) (u : F) :
    let z := U X (s (s (s (s (s (s (s n))))))+j)
    let x₀ := Z z (s (s (s j)))
    let x₁ := Z z (s (s j))
    let x₂ := Z z (s j)
    let x₃ := Z z j
    area x₁ x₂ x₃ = u*area x₀ x₁ x₂ ↔ u = a := by
    have h₀ := stored_tail p c b n (s (s (s j)))
    have h₁ := stored_tail p c b (s n) (s (s j))
    have h₂ := stored_tail p c b (s (s n)) (s j)
    have h₃ := stored_tail p c b (s (s (s n))) j
    rw [TreeN.add_succ,← TreeN.succ_add,TreeN.add_succ,← TreeN.succ_add,
        TreeN.add_succ,← TreeN.succ_add] at h₀
    rw [TreeN.add_succ,← TreeN.succ_add,TreeN.add_succ,← TreeN.succ_add] at h₁
    rw [TreeN.add_succ,← TreeN.succ_add] at h₂
    dsimp only
    rw [h₀,h₁,h₂,h₃]
    exact unique_rate p c b n u

end CNNA.FundedRead
