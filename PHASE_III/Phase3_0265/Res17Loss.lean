import Phase3_0264.LiveLedger
import Phase3_0264.ClockInlet
import Phase3_0265.DurationBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pilot loaded)
open CNNA.ContactTreeN (turn)
open CNNA.DurationBound (gap)
open CNNA.Radiative

namespace CNNA.RadiativeBound

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "H" => bank p c.toPorts
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "Y" => record p c.toPorts
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "Z" => TailLedger.incoming p c.toPorts b
local notation "q" => cl104Beta b
local notation "a" => cl104A b

theorem plus_nn {x y : F} (h : 𝟘 ≤ x) (g : 𝟘 ≤ y) : 𝟘 ≤ x+y := by
    have hh := TreeR.add_le_add h g
    rwa [zero_add] at hh

theorem times_nn {x y : F} (h : 𝟘 ≤ x) (g : 𝟘 ≤ y) : 𝟘 ≤ x*y := by
    have hh := TreeR.mul_le_mul_of_nonneg_left h g
    rwa [mul_zero] at hh

theorem add_bound {x y : F} (h : 𝟘 ≤ y) : x ≤ x+y := by
    have hh := TreeR.add_le_add_left x h
    rwa [add_zero] at hh

theorem left_bound {x y : F} (h : 𝟘 ≤ x) : y ≤ x+y := by
    rw [add_comm]
    exact add_bound h

theorem four_nn : (𝟘 : F) ≤ DurationBound.four := by
    have ho := omegaReal_square_nonneg (𝟙 : F)
    rw [one_mul] at ho
    exact plus_nn (plus_nn ho ho) (plus_nn ho ho)

theorem frame_bound (x v y : V p) (h : r170OrthonormalFrame p v y) :
    D (B p v x,B p y x) ≤ E p x := by
    let d := r174PlaneComplement p v y x
    have h₀ : B p d (r174PlaneProjection p v y x) = 𝟘 := r174Complement_frame p v y x h _ _
    have hh : 𝟘 ≤ B p d d := by
        rw [omegaHaarCompletion_pair_self]
        exact omegaHaarCompletion_energy_nonneg p d
    rw [show B p d d = B p d x + -(B p d (r174PlaneProjection p v y x)) from
        omegaHaarCompletion_pair_difference_right p _ _ _,h₀,neg_zero,add_zero] at hh
    unfold d r174PlaneComplement r174PlaneProjection at hh
    rw [omegaHaarCompletion_pair_difference_left,r169Frame_pair_left,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_comm p x v,
        omegaHaarCompletion_pair_comm p x y] at hh
    exact (TreeR.nonneg_iff _).1 hh

private theorem chord_bound (k : F) (z : C) :
    D (gap (M (turn k) z) z) ≤ DurationBound.four * (k*k) * D z := by
    have hn : 𝟘 ≤ D z := plus_nn (omegaReal_square_nonneg z.1) (omegaReal_square_nonneg z.2)
    have ht : gap (M (turn k) z) z = M (gap (turn k) r173RotationOne) z := by
        unfold gap r173RotationMul r173RotationOne
        simp only [neg_zero,zero_add,right_distrib,neg_mul,one_mul,add_assoc,add_comm]
    have hu := TreeR.mul_le_mul_of_nonneg_left hn
        (DurationBound.chord k r173RotationOne (by
            unfold r173RotationUnit r173RotationNorm r173RotationOne
            rw [one_mul,zero_mul,add_zero]))
    rw [r173Rotation_mul_one,mul_comm (D z),mul_comm (D z)] at hu
    rw [ht,r173Rotation_norm_mul]
    exact hu

def sensitivity (x : V p) := DurationBound.four * (pilot p c x * pilot p c x) * E p x

theorem kick (x : V p) :
    (H (P x) + -H x)*(H (P x) + -H x) ≤ sensitivity p c x * (I x * I x) := by
    let z : C := (B p L x,H x)
    let k := LoadedContact.control p c x
    have hz : D z ≤ E p x := frame_bound p x _ _ (frame p c)
    have h : D (gap (B p L (P x),H (P x)) z) ≤ DurationBound.four * (k*k) * E p x := by
        rw [Radiative.read]
        exact TreeR.le_trans (chord_bound k z)
            (TreeR.mul_le_mul_of_nonneg_left (times_nn four_nn (omegaReal_square_nonneg k)) hz)
    unfold k LoadedContact.control at h
    rw [mul_mul_mul_comm (pilot p c x),← mul_assoc DurationBound.four,mul_right_comm _ (I x * I x)] at h
    exact TreeR.le_trans (left_bound (omegaReal_square_nonneg (B p L (P x) + -B p L x))) h

theorem young (w k h v : F) :
    k*w*(v*v) ≤ k*w*(h*h) + (w*w)*(h*h) + (k*k+k*w)*((v+ -h)*(v+ -h)) := by
    let i := PE.var o
    let j := PE.var (s o)
    let m := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let f := i*m + -(j*(l+ -m))
    have he : k*w*(v*v)+(w*h + -(k*(v+ -h)))*(w*h + -(k*(v+ -h))) =
            k*w*(h*h) + (w*w)*(h*h) + (k*k+k*w)*((v+ -h)*(v+ -h)) :=
        polyCheck_sound (lookup [w,k,h,v]) (show polyCheck
            (j*i*(l*l)+f*f) (j*i*(m*m)+(i*i)*(m*m)+(j*j+j*i)*((l+ -m)*(l+ -m)))
            = true from by decide +kernel)
    rw [← he]
    exact add_bound (omegaReal_square_nonneg _)

end CNNA.RadiativeBound
