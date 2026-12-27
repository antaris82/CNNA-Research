import Phase3_0266.StabilityMargins
import Phase3_0265.SingleWorld

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.LoadedContact (pilot feed)

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r85D_energyNorm
local notation "abs" => SComplex.absR
local notation "two" => (𝟙+𝟙 : F)
local notation "I" => (natR (K := QStar))
local notation "sum" => SComplex.sumRL

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

def ages : TreeN → List TreeN
    | [] => []
    | _::n => n :: ages n

def rate (j : TreeN) : F := ofQ (inv (natCast (K := QStar) (s j)))

theorem rate_pos (j : TreeN) : 𝟘 < rate j :=
    TreeR.ofQ_lt_ofQ (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ j)))

theorem inverse (j : TreeN) : I (s j)*rate j = 𝟙 := by
    unfold rate natR
    rw [← ofQ_mul,mul_inv_cancel' (LocalStar.ne_zero_of_pos (TOField.natCast_pos (TreeN.zero_lt_succ j))),ofQ_one]

theorem next_index (j : TreeN) : I (s j) = 𝟙+I j := by
    change ofQ ((𝟙:QStar)+natCast j) = _
    rw [ofQ_add,ofQ_one]
    rfl

theorem telescope (j : TreeN) : rate j*rate (s j)+rate (s j) = rate j := by
    calc
        _ = rate j * ((𝟙+I (s j))*rate (s j)) := by
            rw [right_distrib,one_mul,left_distrib,← mul_assoc (rate j) (I (s j)),
                mul_comm (rate j) (I (s j)),inverse,one_mul]
        _ = _ := by rw [← next_index,inverse,mul_one]

theorem weight_mass (j : TreeN) : rate j*rate j ≤ two*(rate j*rate (s j)) := by
    have h : I (s (s j)) ≤ two*I (s j) := by
        rw [next_index (s j),right_distrib,one_mul]
        apply TreeR.add_le_add_right
        rw [next_index,← add_zero (𝟙:F)]
        exact TreeR.add_le_add_left _ (TreeR.ofQ_le_ofQ (natCast_nonneg j))
    have hz := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (rate_pos j)) h
    rw [mul_left_comm (rate j) two,mul_comm (rate j) (I (s j)),inverse,mul_one] at hz
    have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (rate_pos (s j))) hz
    rw [← mul_assoc, mul_comm (rate (s j)) (rate j),mul_assoc,
        mul_comm (rate (s j)) (I (s (s j))),inverse,mul_one,
        mul_comm (rate (s j)) two,mul_comm two (rate (s j))] at hh
    have hq := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (rate_pos j)) (show rate j ≤ two*rate (s j) by rwa [mul_comm] at hh)
    rwa [mul_left_comm (rate j) two] at hq

theorem mass_sum (n : TreeN) :
    sum (ages n) (fun j => rate j*rate j) + two*rate n ≤ two := by
    induction n with
    | nil =>
        change 𝟘+two*rate o ≤ two
        have he : rate o = 𝟙 := by
            have h := inverse o
            have hu : I (s o) = 𝟙 := by rw [next_index]; change 𝟙+ofQ 𝟘 = _; rw [ofQ_zero,add_zero]
            rwa [hu,one_mul] at h
        rw [he,mul_one,zero_add]
        exact TreeR.le_refl _
    | cons i n ih =>
        cases i
        change (rate n*rate n+sum (ages n) (fun j => rate j*rate j))+two*rate (s n) ≤ two
        have h := TreeR.add_le_add_right (sum (ages n) (fun j => rate j*rate j)) (weight_mass n)
        have hh := TreeR.add_le_add_right (two*rate (s n)) h
        rw [add_right_comm (two*(rate n*rate (s n))),← left_distrib,telescope,
            add_comm (two*rate n)] at hh
        exact TreeR.le_trans hh ih

theorem mass_bound (n : TreeN) : sum (ages n) (fun j => rate j*rate j) ≤ two := by
    have ht := TreeR.add_le_add_left (sum (ages n) (fun j => rate j*rate j))
        (r84C_mul_nonneg (c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)) (TreeR.le_of_lt (rate_pos n)))
    rw [add_zero] at ht
    exact TreeR.le_trans ht (mass_sum n)

variable (p : N) (c : Site) (b : TreeN)

def weighted (x y : V p) (n : TreeN) : F :=
    sum (ages n) (fun j => (I (s j)*mismatch p c x y j)*(I (s j)*mismatch p c x y j))

theorem budget_sum (x y : V p) (n : TreeN) :
    budget p c x y n = sum (ages n) (fun j => rate j*(I (s j)*mismatch p c x y j)) := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        change budget p c x y n + mismatch p c x y n = rate n*(I (s n)*mismatch p c x y n)+ _
        rw [← mul_assoc,mul_comm (rate n) (I (s n)),inverse,one_mul,ih,add_comm]

theorem weighted_nn (x y : V p) (n : TreeN) : 𝟘 ≤ weighted p c x y n := by
    induction n with
    | nil => exact TreeR.le_refl _
    | cons i n ih =>
        cases i
        exact c109_add_nonneg (omegaReal_square_nonneg _) ih

theorem budget_weighted (x y : V p) (n : TreeN) :
    budget p c x y n * budget p c x y n ≤ two*weighted p c x y n := by
    rw [budget_sum]
    have h := r61C_sumRL_cauchySchwarz rate (fun j => I (s j)*mismatch p c x y j) (ages n)
    have hh := TreeR.mul_le_mul_of_nonneg_left (weighted_nn p c x y n) (mass_bound n)
    rw [mul_comm (weighted p c x y n),mul_comm (weighted p c x y n)] at hh
    exact TreeR.le_trans h hh

theorem uniform_weighted (x y : V p) (m : F) (hm : 𝟘 ≤ m)
    (h : ∀ n, two*weighted p c x y n ≤ m*m) (n : TreeN) :
    dist p (Radiative.orbit p c b x n) (Radiative.orbit p c b y n) ≤
        dist p x y + (two*U p y)*m := by
    apply stable_all p c b x y m
    intro j
    exact r67C_le_of_sq_le _ _ hm (TreeR.le_trans (budget_weighted p c x y j) (h j))

end CNNA.RadiativeStability
