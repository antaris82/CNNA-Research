import LiveLedger
import DurationBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn (slot bank)
open CNNA.LoadedContact (pilot)
open CNNA.ContactTreeN (turn turn_unit denominator recip recip_spec)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => DurationBound.four
local notation "M" => r173RotationMul
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

private theorem midpoint_turn (r h t : F) :
    (M (turn t) (r,h)).2 + -h = t * (r + (M (turn t) (r,h)).1) := by
    let x := PE.var o
    let y := PE.var (s o)
    let k := PE.var (s (s o))
    let v := PE.var (s (s (s o)))
    let α := (PE.one + -(k*k))*v
    let β := (k+k)*v
    let d := (PE.one + k*k)*v
    have hh : (M (turn t) (r,h)).2 + -(denominator t * recip t * h) =
            t * (denominator t * recip t * r + (M (turn t) (r,h)).1) :=
        polyCheck_sound (lookup [r,h,t,recip t]) (show polyCheck
            (β*x + α*y + -(d*y)) (k*(d*x+(α*x + -(β*y)))) = true from by decide +kernel)
    rwa [recip_spec,one_mul,one_mul] at hh

private theorem sum_bound (r v e : F) (hr : r*r ≤ e) (hv : v*v ≤ e) :
    (r+v)*(r+v) ≤ A*e := by
    let x := PE.var o
    let y := PE.var (s o)
    have he : (r+v)*(r+v) + (r+ -v)*(r+ -v) = r*r+v*v+(r*r+v*v) :=
        polyCheck_sound (lookup [r,v]) (show polyCheck
            ((x+y)*(x+y)+(x+ -y)*(x+ -y)) (x*x+y*y+(x*x+y*y)) = true from by decide +kernel)
    have h := TreeR.add_le_add_left ((r+v)*(r+v)) (omegaReal_square_nonneg (r+ -v))
    rw [add_zero,he] at h
    rw [DurationBound.four,right_distrib (𝟙+𝟙) _ e,right_distrib 𝟙,one_mul]
    exact TreeR.le_trans h (TreeR.add_le_add (TreeR.add_le_add hr hv) (TreeR.add_le_add hr hv))

private theorem gain_algebra (h y a q : F) :
    (a*q)*(y*y + -(h*h)) ≤ (q*q)*(h*h) + (a*q+a*a)*((y+ -h)*(y+ -h)) := by
    let u := PE.var o
    let v := PE.var (s o)
    let w := PE.var (s (s o))
    let z := PE.var (s (s (s o)))
    let d := z*u + -(w*(v + -u))
    have he : (a*q)*(y*y + -(h*h)) + (q*h + -(a*(y + -h)))*(q*h + -(a*(y + -h))) =
            (q*q)*(h*h) + (a*q+a*a)*((y+ -h)*(y+ -h)) :=
        polyCheck_sound (lookup [h,y,a,q]) (show polyCheck
            ((w*z)*(v*v + -(u*u)) + d*d) ((z*z)*(u*u)+(w*z+w*w)*((v+ -u)*(v+ -u)))
            = true from by decide +kernel)
    have hh := TreeR.add_le_add_left ((a*q)*(y*y + -(h*h)))
        (omegaReal_square_nonneg (q*h + -(a*(y + -h))))
    rwa [add_zero,he] at hh

private theorem factor_nonneg (q : F) : 𝟘 ≤ A*(q*q) + A*A := by
    have hn := omegaReal_square_nonneg q
    have h := TreeR.add_le_add hn hn
    rw [zero_add] at h
    have hh : 𝟘 ≤ A*(q*q) := by
        rw [DurationBound.four,right_distrib,right_distrib,one_mul]
        have hu := TreeR.add_le_add h h
        rwa [zero_add] at hu
    have he := TreeR.add_le_add hh (omegaReal_square_nonneg A)
    rwa [zero_add] at he

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "U" => pilot p c
local notation "P" => contact p c
local notation "Q" => (cl104Beta b * cl104Beta b)

theorem bank_increment (x : V p) :
    H (P x) + -H x = U x * I x * (B p L x + B p L (P x)) := by
    have h := midpoint_turn (B p L x) (H x) (LoadedContact.control p c x)
    rw [← read p c x] at h
    exact h

theorem bank_increment_bound (x : V p) :
    (H (P x) + -H x)*(H (P x) + -H x) ≤ (U x * I x)*(U x * I x)*(A*E p x) := by
    have hr := ff_amp_unit_pair_square p L x (LoadedContact.same p c o)
    have hv := ff_amp_unit_pair_square p L (P x) (LoadedContact.same p c o)
    have he : B p (P x) (P x) = B p x x :=
        r174AmbientRotation_pair p _ _ x x (frame p c) _ (turn_unit _)
    rw [he] at hv
    have hh := sum_bound _ _ _ hr hv
    rw [omegaHaarCompletion_pair_self] at hh
    rw [bank_increment,mul_mul_mul_comm]
    exact TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg _) hh

theorem gain_step (x : V p) :
    (A*Q)*(H (P x)*H (P x) + -(H x*H x)) ≤
        (Q*Q)*(H x*H x) + ((A*Q+A*A)*A*(U x*U x)*E p x)*(I x*I x) := by
    have hh := TreeR.mul_le_mul_of_nonneg_left (factor_nonneg (cl104Beta b))
        (bank_increment_bound p c x)
    apply TreeR.le_trans (gain_algebra (H x) (H (P x)) A Q)
    apply TreeR.add_le_add_left
    have he (a u i e : F) : a*((u*i)*(u*i)*(A*e)) = (a*A*(u*u)*e)*(i*i) := by
        simp only [mul_comm,mul_left_comm]
    rwa [he] at hh

end CNNA.Radiative
