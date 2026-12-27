import Phase3_0266.StabilityWeighted

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.LoadedContact (pilot feed)
open CNNA.InfiniteBlocks (trim kept private_mode)

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "U" => r85D_energyNorm
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "abs" => SComplex.absR
local notation "two" => (𝟙+𝟙 : F)
local notation "I" => (natR (K := QStar))
local notation "sum" => SComplex.sumRL
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "W" => ffLateralIn p c.g.second
local notation "J" => ffLateralOut p c.g.second o
local notation "Q" => FullReturn.inletCut c.toPorts
local notation "Y" => trim p c

theorem trim_pilot (x : V p) (d : TreeN) : pilot p c (Y x d) = pilot p c x :=
    kept p c x _ d (private_mode p c c.l c.si _ _)

theorem trim_feed_before (x : V p) (d n : TreeN) (hn : n <ₚ s d) :
    feed p c (Y x d) n = feed p c x n := by
    cases n with
    | nil => exact kept p c x J d (private_mode p c c.g.secondOut c.g.secondSeparate o d)
    | cons h n =>
        cases h
        exact kept p c x (W n) d (ff_record_tail_before_age_dark p (ClockInlet.inlet c.g.second) d n
            (by cases hn with | succ_lt _ _ h => exact h))

theorem trim_feed_after (x : V p) (d n : TreeN) (hn : s d ≤ₚ n) :
    feed p c (Y x d) n = 𝟘 := by
    cases n with
    | nil => cases hn
    | cons h n =>
        cases h
        exact FullReturn.remote_zero p c.toPorts x d n (by cases hn with | succ_le _ _ h => exact h)

theorem trim_error (x : V p) (d : TreeN) :
    dist p x (Y x d)*dist p x (Y x d) = E p (P p (Q d) x) := by
    rw [dist_sq]
    have hh : D p x (Y x d) = P p (Q d) x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        have he : B p z (P p (Q d) x) + B p z (Y x d) = B p z x := by
            rw [← omegaHaarCompletion_pair_add_right]
            exact congrArg (B p z) (omegaHaarCompletion_residual_decompose p (Q d) x)
        rw [omegaHaarCompletion_pair_difference_right,← he,add_assoc,add_neg_cancel,add_zero]
    rw [hh]

theorem mismatch_before (x : V p) (d n : TreeN) (hn : n <ₚ s d) :
    mismatch p c x (Y x d) n = 𝟘 := by
    rw [mismatch,trim_pilot,trim_feed_before p c x d n hn,add_neg_cancel,SComplex.absR_zero]

theorem mismatch_after (x : V p) (d n : TreeN) (hn : s d ≤ₚ n) :
    mismatch p c x (Y x d) n = abs (pilot p c x*feed p c x n) := by
    rw [mismatch,trim_feed_after p c x d n hn,mul_zero,neg_zero,add_zero]

def cutRate (d j : TreeN) : F :=
    if d ≤ₚ j then rate j else 𝟘

theorem cut_mass_before (d n : TreeN) (hn : n ≤ₚ d) :
    sum (ages n) (fun j => cutRate d j*cutRate d j) = 𝟘 := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        have hn' := TreeN.lt_of_succ_le hn
        have hne : ¬ d ≤ₚ n := fun h => TreeN.not_lt_of_le h hn'
        change cutRate d n*cutRate d n+sum (ages n) _ = _
        rw [cutRate,ite_eq_right hne,zero_mul,zero_add,ih (TreeN.le_of_lt hn')]

theorem cut_mass_after (d n : TreeN) (hn : d ≤ₚ n) :
    sum (ages n) (fun j => cutRate d j*cutRate d j) + two*rate n ≤ two*rate d := by
    induction n with
    | nil =>
        have he := TreeN.le_antisymm hn (TreeN.zero_le d)
        rw [he]
        change 𝟘+two*rate o ≤ two*rate o
        rw [zero_add]
        exact TreeR.le_refl _
    | cons h n ih =>
        cases h
        rcases TreeN.le_or_lt d n with h₁|h₁
        · change (cutRate d n*cutRate d n+sum (ages n) _)+two*rate (s n) ≤ _
          rw [cutRate,ite_eq_left h₁]
          have h := TreeR.add_le_add_right (sum (ages n) (fun j => cutRate d j*cutRate d j)) (weight_mass n)
          have hh := TreeR.add_le_add_right (two*rate (s n)) h
          rw [add_right_comm (two*(rate n*rate (s n))),← left_distrib,telescope,
              add_comm (two*rate n)] at hh
          exact TreeR.le_trans hh (ih h₁)
        · have he := TreeN.le_antisymm hn (TreeN.succ_le_of_lt h₁)
          rw [← he,cut_mass_before _ _ (TreeN.le_refl _),zero_add]
          exact TreeR.le_refl _

theorem cut_mass_bound (d n : TreeN) :
    sum (ages n) (fun j => cutRate d j*cutRate d j) ≤ two*rate d := by
    have h2 : 𝟘 ≤ two := c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
    rcases TreeN.le_or_lt d n with hn|hn
    · have hh := TreeR.add_le_add_left (sum (ages n) (fun j => cutRate d j*cutRate d j))
          (r84C_mul_nonneg h2 (TreeR.le_of_lt (rate_pos n)))
      rw [add_zero] at hh
      exact TreeR.le_trans hh (cut_mass_after d n hn)
    · rw [cut_mass_before d n (TreeN.le_of_lt hn)]
      exact r84C_mul_nonneg h2 (TreeR.le_of_lt (rate_pos d))

theorem cut_budget_sum (x : V p) (d n : TreeN) :
    budget p c x (Y x d) n =
        sum (ages n) (fun j => cutRate (s d) j*(I (s j)*mismatch p c x (Y x d) j)) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change budget p c x (Y x d) n+mismatch p c x (Y x d) n = cutRate (s d) n * _ + _
        rw [ih]
        rcases TreeN.le_or_lt (s d) n with hn|hn
        · rw [cutRate,ite_eq_left hn,← mul_assoc,mul_comm (rate n) (I (s n)),inverse,one_mul,add_comm]
        · have hh : ¬ s d ≤ₚ n := fun h => TreeN.not_lt_of_le h hn
          rw [cutRate,ite_eq_right hh,mismatch_before p c x d n hn,zero_mul,zero_add,add_zero]

theorem cut_weighted (x : V p) (d n : TreeN) :
    budget p c x (Y x d) n * budget p c x (Y x d) n ≤
        (two*rate (s d))*weighted p c x (Y x d) n := by
    rw [cut_budget_sum]
    have h := r61C_sumRL_cauchySchwarz (cutRate (s d)) (fun j => I (s j)*mismatch p c x (Y x d) j) (ages n)
    have hh := TreeR.mul_le_mul_of_nonneg_left (weighted_nn p c x (Y x d) n) (cut_mass_bound (s d) n)
    rw [mul_comm (weighted p c x (Y x d) n),mul_comm (weighted p c x (Y x d) n)] at hh
    exact TreeR.le_trans h hh

theorem cut_uniform (x : V p) (d : TreeN) (m : F) (hm : 𝟘 ≤ m)
    (h : ∀ n, (two*rate (s d))*weighted p c x (Y x d) n ≤ m*m) (n : TreeN) :
    dist p (Radiative.orbit p c b x n) (Radiative.orbit p c b (Y x d) n) ≤
        dist p x (Y x d) + (two*U p (Y x d))*m := by
    apply stable_all p c b x (Y x d) m
    intro j
    exact r67C_le_of_sq_le _ _ hm (TreeR.le_trans (cut_weighted p c x d j) (h j))

end CNNA.RadiativeStability
