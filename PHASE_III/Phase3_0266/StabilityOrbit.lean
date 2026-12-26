import Phase3_0266.StabilityNorm

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.ContactTreeN (turn turn_unit)
open CNNA.Radiative
open CNNA.LoadedContact (pilot feed control)

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "U" => r85D_energyNorm
local notation "R" => r174AmbientRotation
local notation "two" => (𝟙+𝟙 : F)
local notation "abs" => SComplex.absR

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "K" => cl104U p c.g.first c.k
local notation "T" => round p c.toPorts b
local notation "C" => contact p c
local notation "G" => Radiative.step p c b
local notation "O" => orbit p c b
local notation "Q" => control p c

theorem contact_energy (x : V p) : E p (C x) = E p x := by
    rw [← omegaHaarCompletion_pair_self,contact,
        r174AmbientRotation_pair p _ _ _ _ (frame p c) _ (turn_unit _),
        omegaHaarCompletion_pair_self]

theorem contact_dist (x y : V p) :
    dist p (C x) (C y) ≤ dist p x y + (two*abs (Q x+ -(Q y)))*U p y := by
    let f := R p (L o) K (turn (Q x))
    have hi := dist_iso p f (fun a d => r174AmbientRotation_pair p _ _ a d (frame p c) _ (turn_unit _)) x y
    have ht := dist_triangle p (C x) (f y) (C y)
    change dist p (C x) (C y) ≤ dist p (f x) (f y) + dist p (f y) (C y) at ht
    rw [hi] at ht
    exact TreeR.le_trans ht (TreeR.add_le_add_left _ (chord_norm p (L o) K y (frame p c) (Q x) (Q y)))

theorem step_dist (x y : V p) :
    dist p (G x) (G y) ≤ dist p x y + (two*abs (Q x+ -(Q y)))*U p y := by
    unfold Radiative.step
    rw [dist_iso p T (round_pair p c.toPorts b)]
    exact contact_dist p c x y

def mismatch (x y : V p) (n : TreeN) : F :=
    abs (pilot p c x*feed p c x n + -(pilot p c y*feed p c y n))

def budget (x y : V p) : TreeN → F
    | [] => 𝟘
    | _ :: n => budget x y n + mismatch p c x y n

theorem budget_nn (x y : V p) (n : TreeN) : 𝟘 ≤ budget p c x y n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons i n ih =>
        cases i
        exact c109_add_nonneg ih (SComplex.absR_nonneg _)

theorem match_control (x y : V p) (n : TreeN) :
    abs (Q (O x n)+ -(Q (O y n))) = mismatch p c x y n := by
    rw [CNNA.LoadedContact.control,CNNA.LoadedContact.control,pilot_orbit,pilot_orbit,arrival,arrival]
    rfl

theorem orbit_norm (x : V p) (n : TreeN) : U p (O x n) = U p x := by
    unfold r85D_energyNorm
    rw [orbit_energy]

theorem finite (x y : V p) (n : TreeN) :
    dist p (O x n) (O y n) ≤ dist p x y + (two*U p y)*budget p c x y n := by
    induction n with
    | nil =>
        change dist p x y ≤ dist p x y + (two*U p y)*𝟘
        rw [mul_zero,add_zero]
        exact TreeR.le_refl _
    | cons i n ih =>
        cases i
        change dist p (G (O x n)) (G (O y n)) ≤
            dist p x y + (two*U p y)*(budget p c x y n + mismatch p c x y n)
        have ht := step_dist p c b (O x n) (O y n)
        rw [match_control,orbit_norm,mul_right_comm two] at ht
        exact TreeR.le_trans ht (by
            rw [left_distrib,← add_assoc]
            exact TreeR.add_le_add_right _ ih)

theorem finite_contact (x y : V p) (n : TreeN) :
    dist p (C (O x n)) (C (O y n)) ≤
        dist p x y + (two*U p y)*budget p c x y (s n) := by
    have h := finite p c b x y (s n)
    change dist p (T (C (O x n))) (T (C (O y n))) ≤ _ at h
    rw [dist_iso p T (round_pair p c.toPorts b)] at h
    exact h

theorem stable_all (x y : V p) (m : F) (h : ∀ n, budget p c x y n ≤ m) (n : TreeN) :
    dist p (O x n) (O y n) ≤ dist p x y + (two*U p y)*m := by
    have h2 : 𝟘 ≤ two := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    exact TreeR.le_trans (finite p c b x y n) (TreeR.add_le_add_left _
        (TreeR.mul_le_mul_of_nonneg_left (r84C_mul_nonneg h2 (r85D_energyNorm_nonneg p y)) (h n)))

theorem bounded_read (v x y : V p) (hv : B p v v = 𝟙) (n : TreeN) :
    abs (B p v (O x n)+ -(B p v (O y n))) ≤
        dist p x y + (two*U p y)*budget p c x y n :=
    TreeR.le_trans (read_bound p v _ _ hv) (finite p c b x y n)

end CNNA.RadiativeStability
