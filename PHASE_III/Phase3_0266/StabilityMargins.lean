import Phase3_0266.StabilityOrbit
import Phase3_0264.LiveDischarge
import Phase3_0265.FixedRadiativeRecord

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.Radiative

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "U" => r85D_energyNorm
local notation "abs" => SComplex.absR
local notation "two" => (𝟙+𝟙 : F)

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem abs_mul (a b : F) : abs (a*b) = abs a*abs b := by
    rw [← r85D_sqrt_square_absR (a*b),mul_mul_mul_comm,
        r85D_sqrt_mul _ _ (omegaReal_square_nonneg a) (omegaReal_square_nonneg b),
        r85D_sqrt_square_absR,r85D_sqrt_square_absR]

theorem abs_probe (p : N) (v x : V p) (hv : B p v v = 𝟙) :
    abs (B p v x) ≤ U p x := by
    apply r67C_le_of_sq_le _ _ (r85D_energyNorm_nonneg p x)
    rw [r85D_absR_square,r85D_energyNorm_square,← omegaHaarCompletion_pair_self]
    exact ff_amp_unit_pair_square p _ _ hv

theorem square_error (a d m e : F) (ha : abs a ≤ m) (hd : abs d ≤ m)
    (he : abs (a+ -d) ≤ e) :
    abs (a*a+ -(d*d)) ≤ (m+m)*e := by
    have hf : a*a+ -(d*d) = (a+d)*(a+ -d) := by
        let X := PE.var o
        let Y := PE.var (s o)
        exact fast_sound (lookup [a,d]) (show fastCheck (X*X+ -(Y*Y)) ((X+Y)*(X+ -Y)) = true from by decide +kernel)
    rw [hf,abs_mul]
    have hm := TreeR.le_trans (SComplex.absR_add_le a d) (TreeR.add_le_add ha hd)
    have hn := TreeR.le_trans (SComplex.absR_nonneg (a+d)) hm
    have hv := TreeR.mul_le_mul_of_nonneg_left (SComplex.absR_nonneg (a+ -d)) hm
    rw [mul_comm (abs (a+ -d)),mul_comm (abs (a+ -d))] at hv
    exact TreeR.le_trans hv (TreeR.mul_le_mul_of_nonneg_left hn he)

theorem read_positive (a d e t : F) (h : abs (a+ -d) ≤ e) (ht : t+e < a) : t < d := by
    have hh := SComplex.le_of_absR_sub_le h
    have hk := TreeR.lt_of_lt_of_le ht (show a ≤ d+e by rwa [add_comm])
    have hz := TreeR.add_lt_add_right (-e) hk
    rwa [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hz

theorem read_negative (a d e t : F) (h : abs (a+ -d) ≤ e) (ht : a+e < -t) : d < -t :=
    TreeR.lt_of_le_of_lt (SComplex.ge_of_absR_sub_le h) (by rwa [add_comm] at ht)

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "O" => orbit p c b
local notation "C" => contact p c
local notation "M" => dist p
local notation "H" => bank p c.toPorts

def debit (x : V p) : F := B p (L o) x * B p (L o) x +
    -(B p (L o) (C x) * B p (L o) (C x))

def tolerance (x y : V p) (n : TreeN) : F :=
    dist p x y + (two*U p y)*budget p c x y n

theorem debit_error (x y : V p) (n : TreeN) (m : F) (hx : U p x ≤ m) (hy : U p y ≤ m) :
    abs (debit p c (O x n) + -(debit p c (O y n))) ≤
        (m+m)*(tolerance p c x y n + tolerance p c x y (s n)) := by
    let v := L o
    let a := B p v (O x n)
    let d := B p v (O y n)
    let u := B p v (C (O x n))
    let w := B p v (C (O y n))
    have hv : B p v v = 𝟙 := LoadedContact.same p c o
    have ha : abs a ≤ m := TreeR.le_trans (abs_probe p v _ hv) (by rwa [orbit_norm])
    have hd : abs d ≤ m := TreeR.le_trans (abs_probe p v _ hv) (by rwa [orbit_norm])
    have hcn (z : V p) : U p (C z) = U p z := by
        unfold r85D_energyNorm
        rw [contact_energy]
    have hu : abs u ≤ m := TreeR.le_trans (abs_probe p v _ hv) (by rwa [hcn,orbit_norm])
    have hw : abs w ≤ m := TreeR.le_trans (abs_probe p v _ hv) (by rwa [hcn,orbit_norm])
    have h1 : abs (a+ -d) ≤ tolerance p c x y n := bounded_read p c b v x y hv n
    have h2 : abs (u+ -w) ≤ tolerance p c x y (s n) :=
        TreeR.le_trans (read_bound p v _ _ hv) (finite_contact p c b x y n)
    have he : debit p c (O x n)+ -(debit p c (O y n)) =
        (a*a+ -(d*d)) + -(u*u+ -(w*w)) := by
        change (a*a+ -(u*u))+ -((d*d)+ -(w*w)) = _
        rw [neg_add,neg_neg,add_add_add_comm,neg_add,neg_neg]
    rw [he,left_distrib]
    have ht := SComplex.absR_add_le (a*a+ -(d*d)) (-(u*u+ -(w*w)))
    rw [SComplex.absR_neg] at ht
    exact TreeR.le_trans ht (TreeR.add_le_add (square_error a d m _ ha hd h1)
        (square_error u w m _ hu hw h2))

theorem positive_debit (x y : V p) (n : TreeN) (m : F) (hx : U p x ≤ m) (hy : U p y ≤ m)
    (ht : (m+m)*(tolerance p c x y n+tolerance p c x y (s n)) < debit p c (O x n)) :
    𝟘 < debit p c (O y n) := by
    apply read_positive _ _ _ 𝟘 (debit_error p c b x y n m hx hy)
    rwa [zero_add]

theorem fresh_stable (x y : V p) (n : TreeN) :
    abs (fresh p c.toPorts (O x n) + -(fresh p c.toPorts (O y n))) ≤ tolerance p c x y n :=
    bounded_read p c b _ x y (FixedRecord.output_unit p c _) n

theorem stored_stable (x y : V p) (n j : TreeN) :
    abs (B p (L (s (s (s o)))) (omegaHaarCompletion_reminimize p (FixedRecord.region c)
        (O (FixedRecord.capture p c (O x n)) j)) +
        -(B p (L (s (s (s o)))) (omegaHaarCompletion_reminimize p (FixedRecord.region c)
        (O (FixedRecord.capture p c (O y n)) j)))) ≤ tolerance p c x y n := by
    rw [FixedRecord.captured_fixed,FixedRecord.captured_fixed]
    exact fresh_stable p c b x y n

end CNNA.RadiativeStability
