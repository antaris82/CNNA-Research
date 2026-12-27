import Phase3_0266.PairBudget
import Phase3_0264.ClockCharge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.Radiative (occupation)

namespace CNNA.OutletBudget

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "A" => occupation p c
local notation "Y" => ffLateralOut p c.g.second
local notation "L" => ffLateralLimit p c.g.second true
local notation "I" => ClockCharge.release p c.g.second

theorem as_release (x : V p) (n : TreeN) :
    A x n = I (L x) n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change A x n + B p (Y (s n)) x * B p (Y (s n)) x = I (L x) (s n)
        rw [ih,ClockCharge.release_step,ClockCharge.occupation,ClockCharge.reverse_read]

theorem bound (x : V p) (n : TreeN) : A x n ≤ E p x := by
    have h := ClockCharge.release_budget p c.g.second (L x) n
    have he : E p (L x) = E p x := by
        rw [← omegaHaarCompletion_pair_self,ff_lateral_limit_pair,omegaHaarCompletion_pair_self]
    rw [as_release,← he]
    exact TreeR.le_trans h.1 h.2

theorem nonnegative (x : V p) (n : TreeN) : 𝟘 ≤ A x n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        have g := TreeR.add_le_add ih (omegaReal_square_nonneg (B p (Y (s n)) x))
        rw [zero_add] at g
        exact g

private theorem zero_square (x : F) (h : x*x = 𝟘) : x = 𝟘 := by
    apply TreeR.eq_of_not_apart
    intro ha
    obtain ⟨y,hy⟩ := TreeR.exists_inv_of_apart ha
    have he : x = 𝟘 := by
        have e := congrArg (fun z => z*y) h
        change (x*x)*y = 𝟘*y at e
        rwa [mul_assoc,hy,mul_one,zero_mul] at e
    exact TreeR.ne_of_apart ha he

theorem dark_difference (x y : V p) (n : TreeN) (hy : A y n = 𝟘) :
    A (D p x y) n = A x n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        let a := B p (Y (s n)) y
        change A y n + a*a = 𝟘 at hy
        have hh := TreeR.add_le_add_left (A y n) (omegaReal_square_nonneg a)
        rw [add_zero,hy] at hh
        have h₀ := TreeR.le_antisymm hh (nonnegative p c y n)
        rw [h₀,zero_add] at hy
        have hz : B p (Y (s n)) y = 𝟘 := zero_square a hy
        rw [occupation,occupation,ih h₀,omegaHaarCompletion_pair_difference_right,hz,neg_zero,add_zero]

theorem observed (x y : V p) (U : V p → V p) (n : TreeN)
    (hu : ∀ v w, B p (U v) (U w) = B p v w) (hy : A (U y) n = 𝟘) :
    A (U x) n ≤ E p (D p x y) := by
    rw [← dark_difference p c (U x) (U y) n hy,← IsometricLimit.distance p U hu x y]
    exact bound p c _ n

theorem limit_cost (x y : V p) (U : TreeN → V p → V p) (j : TreeN → TreeN) (q : F)
    (hu : ∀ n v w, B p (U n v) (U n w) = B p v w)
    (hy : ∀ n, A (U n y) (j n) = 𝟘)
    (hx : ConvergesTo (fun n => A (U n x) (j n)) q) :
    q ≤ E p (D p x y) := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨n,hn⟩ := hx k
    exact TreeR.le_trans (hn n (TreeN.le_refl _)).2
        (TreeR.add_le_add_right _ (observed p c x y (U n) (j n) (hu n) (hy n)))

end CNNA.OutletBudget
