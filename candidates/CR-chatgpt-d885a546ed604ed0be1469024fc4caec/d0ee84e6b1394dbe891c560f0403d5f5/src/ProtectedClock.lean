import FundedFlux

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

def differences (x y z u : F) := area (y+ -x) (z+ -y) (u+ -z)
def instrument (g d x : F) : F := g*x+d

theorem affine_area (g d x y z u : F) :
    differences (instrument g d x) (instrument g d y) (instrument g d z) (instrument g d u) =
    (g*g)*differences x y z u := by
    have e (i j : F) : instrument g d i + -instrument g d j = g*(i+ -j) := by
        rw [instrument,instrument,neg_add,add_add_add_comm,add_neg_cancel,add_zero,left_distrib,mul_neg]
    rw [differences,e,e,e,differences,area,area,mul_mul_mul_comm g _ g,mul_mul_mul_comm g _ g,
        left_distrib (g*g),mul_neg]

theorem difference_area (n : TreeN) :
    differences (r n) (r (s n)) (r (s (s n))) (r (s (s (s n)))) =
        (q*q)*gapArea p c b n := by
    have h : q*q = 𝟙+a+ -t := by
        rw [traceCoeff,left_distrib,mul_one,neg_add,← add_assoc,add_assoc 𝟙,add_neg_cancel,add_zero]
        rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]
    rw [h,gapArea,next_sample p c b (s n),next_sample p c b n]
    let x := PE.var o
    let y := PE.var (s o)
    let l := PE.var (s (s o))
    let v := PE.var (s (s (s o)))
    let z := l*y+ -(v*x)
    let u := l*z+ -(v*y)
    exact fast_sound (lookup [r n,r (s n),t,a]) (show fastCheck
        ((z+ -y)*(z+ -y)+ -((y+ -x)*(u+ -z))) ((PE.one+v+ -l)*(y*y+ -(x*z))) = true from by decide +kernel)

def sensed (g d : F) (n : TreeN) : F := instrument g d (r n)
def observedArea (g d : F) (n : TreeN) : F :=
    let y := sensed p c b g d
    differences (y n) (y (s n)) (y (s (s n))) (y (s (s (s n))))

theorem observed_factor (g d : F) (n : TreeN) :
    observedArea p c b g d n = (g*g)*((q*q)*gapArea p c b n) := by
    unfold observedArea sensed
    rw [affine_area,difference_area]

theorem affine_clock (g d : F) (hg : g ≠ 𝟘) (n : TreeN) (u : F) :
    observedArea p c b g d (s n) = u*observedArea p c b g d n ↔ u = a := by
    rw [observed_factor,observed_factor,mul_left_comm u (g*g),mul_left_comm u (q*q)]
    have h := r171Positive_ne_zero _ (beta_interval b).1
    constructor
    · intro he
      exact (unique_rate p c b n u).mp
          (TreeR.mul_left_cancel_of_ne h (TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' hg hg) he))
    · intro he
      rw [he,area_step]

def skipArea (n : TreeN) := area (r n) (r (s (s n))) (r (s (s (s (s n)))))

theorem skip_factor (n : TreeN) :
    skipArea p c b n = (t*t)*gapArea p c b n := by
    rw [skipArea,gapArea,next_sample p c b (s (s n)),next_sample p c b (s n),next_sample p c b n]
    let x := PE.var o
    let y := PE.var (s o)
    let l := PE.var (s (s o))
    let v := PE.var (s (s (s o)))
    let z := l*y+ -(v*x)
    let u := l*z+ -(v*y)
    exact fast_sound (lookup [r n,r (s n),t,a]) (show fastCheck
        (z*z+ -(x*(l*u+ -(v*z)))) ((l*l)*(y*y+ -(x*z))) = true from by decide +kernel)

theorem double_stride (n : TreeN) (u : F) :
    skipArea p c b (s (s n)) = u*skipArea p c b n ↔ u = a*a := by
    have ht : t ≠ 𝟘 := by
        intro he
        apply packet_defect_ne p c b n
        rw [packet_defect,he,zero_mul,zero_add,square,zero_mul]
    rw [skip_factor,skip_factor,area_step,area_step,← mul_assoc a a,mul_left_comm u (t*t)]
    constructor
    · intro he
      have hh := TreeR.mul_left_cancel_of_ne (TreeR.mul_ne_zero' ht ht) he
      rw [mul_comm _ (gapArea p c b n),mul_comm u] at hh
      exact (TreeR.mul_left_cancel_of_ne (area_ne p c b n) hh).symm
    · intro he
      rw [he]
end CNNA.FundedRead
