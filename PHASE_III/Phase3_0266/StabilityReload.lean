import Phase3_0266.StabilityInitial

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.Radiative
open CNNA.LoadedContact (control pilot feed)
open CNNA.ContactTreeN (turn_unit)

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "U" => r85D_energyNorm
local notation "abs" => SComplex.absR
local notation "two" => (𝟙+𝟙 : F)

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "C" => Radiative.contact p c
local notation "G" => Radiative.step p c b
local notation "H" => DonorReload.next p c b
local notation "R" => DonorReload.run p c b
local notation "L" => mode p c.g.first c.l
local notation "Q" => LoadedContact.control p c
local notation "W" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)

theorem reload_dist (x y : V p) : dist p (H x) (H y) = dist p (G x) (G y) := by
    unfold DonorReload.next SiblingCapture.next
    rw [dist_iso p (DonorReload.swap p c) (DonorReload.swap_pair p c),
        dist_iso p (ffLateralLimit p (ffDRPSiblingSideSite c.g.first.node) false)
            (ff_lateral_limit_pair p _ _),
        dist_iso p (SiblingCapture.write p c) (SiblingCapture.write_pair p c)]

theorem reload_control (x y : V p) (n : TreeN) :
    abs (Q (R x n)+ -(Q (R y n))) = mismatch p c x y n := by
    rw [LoadedContact.control,LoadedContact.control,DonorReload.run_pilot,DonorReload.run_pilot,
        DonorReload.run_arrival,DonorReload.run_arrival]
    rfl

theorem reload_norm (x : V p) (n : TreeN) : U p (R x n) = U p x := by
    unfold r85D_energyNorm
    rw [DonorReload.run_energy]

theorem reload_finite (x y : V p) (n : TreeN) :
    dist p (R x n) (R y n) ≤ tolerance p c x y n := by
    induction n with
    | nil =>
        change dist p x y ≤ dist p x y+(two*U p y)*𝟘
        rw [mul_zero,add_zero]
        exact TreeR.le_refl _
    | cons i n ih =>
        cases i
        change dist p (H (R x n)) (H (R y n)) ≤ dist p x y+(two*U p y)*
            (budget p c x y n+mismatch p c x y n)
        rw [reload_dist]
        have ht := step_dist p c b (R x n) (R y n)
        rw [reload_control,reload_norm,mul_right_comm two] at ht
        exact TreeR.le_trans ht (by
            rw [left_distrib,← add_assoc]
            exact TreeR.add_le_add_right _ ih)

theorem reload_contact_finite (x y : V p) (n : TreeN) :
    dist p (C (R x n)) (C (R y n)) ≤ tolerance p c x y (s n) := by
    have hh := reload_finite p c b x y (s n)
    change dist p (H (R x n)) (H (R y n)) ≤ _ at hh
    rw [reload_dist,Radiative.step,Radiative.step,dist_iso p (round p c.toPorts b) (round_pair p c.toPorts b)] at hh
    exact hh

theorem reload_debit_error (x y : V p) (n : TreeN) (m : F) (hx : U p x ≤ m) (hy : U p y ≤ m) :
    abs (debit p c (R x n) + -(debit p c (R y n))) ≤
        (m+m)*(tolerance p c x y n+tolerance p c x y (s n)) := by
    let v := L o
    let a := B p v (R x n)
    let d := B p v (R y n)
    let u := B p v (C (R x n))
    let w := B p v (C (R y n))
    have hv : B p v v = 𝟙 := LoadedContact.same p c o
    have ha : abs a ≤ m := TreeR.le_trans (abs_probe p v _ hv) (by rwa [reload_norm])
    have hd : abs d ≤ m := TreeR.le_trans (abs_probe p v _ hv) (by rwa [reload_norm])
    have hcn (z : V p) : U p (C z) = U p z := by
        unfold r85D_energyNorm
        rw [contact_energy]
    have hu : abs u ≤ m := TreeR.le_trans (abs_probe p v _ hv) (by rwa [hcn,reload_norm])
    have hw : abs w ≤ m := TreeR.le_trans (abs_probe p v _ hv) (by rwa [hcn,reload_norm])
    have h1 : abs (a+ -d) ≤ tolerance p c x y n :=
        TreeR.le_trans (read_bound p v _ _ hv) (reload_finite p c b x y n)
    have h2 : abs (u+ -w) ≤ tolerance p c x y (s n) :=
        TreeR.le_trans (read_bound p v _ _ hv) (reload_contact_finite p c b x y n)
    have he : debit p c (R x n)+ -(debit p c (R y n)) =
        (a*a+ -(d*d)) + -(u*u+ -(w*w)) := by
        change (a*a+ -(u*u))+ -((d*d)+ -(w*w)) = _
        rw [neg_add,neg_neg,add_add_add_comm,neg_add,neg_neg]
    rw [he,left_distrib]
    have ht := SComplex.absR_add_le (a*a+ -(d*d)) (-(u*u+ -(w*w)))
    rw [SComplex.absR_neg] at ht
    exact TreeR.le_trans ht (TreeR.add_le_add (square_error a d m _ ha hd h1)
        (square_error u w m _ hu hw h2))

theorem reload_debit_positive (x y : V p) (n : TreeN) (m : F) (hx : U p x ≤ m) (hy : U p y ≤ m)
    (ht : (m+m)*(tolerance p c x y n+tolerance p c x y (s n)) < debit p c (R x n)) :
    𝟘 < debit p c (R y n) := by
    apply read_positive _ _ _ 𝟘 (reload_debit_error p c b x y n m hx hy)
    rwa [zero_add]

theorem reload_record_stable (x y : V p) (n j : TreeN) :
    abs (B p (W (s j)) (P p (SiblingCapture.recordCut c) (R x (s n+j))) +
        -(B p (W (s j)) (P p (SiblingCapture.recordCut c) (R y (s n+j))))) ≤ tolerance p c x y (s n) := by
    rw [DonorReload.permanent,DonorReload.permanent]
    have h := reload_finite p c b x y (s n)
    change dist p (H (R x n)) (H (R y n)) ≤ _ at h
    rw [reload_dist] at h
    exact TreeR.le_trans (read_bound p _ _ _ (FixedRecord.output_unit p c _)) h

end CNNA.RadiativeStability
