import BornCriterion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
open CNNA.EarlyInlet
namespace CNNA.NeighborWitness

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaHaarCompletion_energy
local notation "H" => c109Half
local infix:50 " ≤ₚ " => TreeN.PathLE

theorem weight_zero_iff (z : C) (d : Bool) : weight d z = 𝟘 ↔ axis d z = 𝟘 := by
    constructor
    · intro h
      have hh : weight d z + weight d z = axis d z * axis d z := by
          unfold weight
          rw [← left_distrib,c109_half_double,mul_one]
      rw [h,zero_add] at hh
      exact TreeR.eq_of_not_not_eq fun hne => TreeR.mul_ne_zero' hne hne hh.symm
    · intro h
      rw [weight,h,zero_mul,zero_mul]

variable (p : N) (c : SixArm.Site)

theorem weight_le_mass (x : V p) (d : Bool) (j : TreeN) :
        weight d (SixArm.inlet p c x j) ≤ mass p c x d := by
    have hh := (mass_lub p c x d).1 (s j)
    rw [tally_last] at hh
    have ht := TreeR.add_le_add_left (weight d (SixArm.inlet p c x j))
        (tally_nonneg _ (positive_weight d) j (SixArm.inlet p c x))
    rw [add_zero] at ht
    exact TreeR.le_trans ht hh

theorem mass_zero_iff (x : V p) (d : Bool) :
        mass p c x d = 𝟘 ↔ ∀ j, axis d (SixArm.inlet p c x j) = 𝟘 := by
    constructor
    · intro h j
      have hh := weight_le_mass p c x d j
      rw [h] at hh
      exact (weight_zero_iff _ d).mp (TreeR.le_antisymm hh (positive_weight _ _))
    · intro h
      have e (n : TreeN) : tally (weight d) n (SixArm.inlet p c x) = 𝟘 := by
          induction n with
          | nil => rfl
          | cons a n ih =>
              cases a
              change tally (weight d) (s n) (SixArm.inlet p c x) = 𝟘
              rw [tally_last,ih,(weight_zero_iff _ d).mpr (h n),zero_add]
      have h1 := mass_limit p c x d
      rw [funext e] at h1
      exact TreeR.limit_unique h1 (omegaRealConverges_constant 𝟘)

theorem plus_zero_iff (x : V p) :
        mass p c x false = 𝟘 ↔ ∀ j, (SixArm.inlet p c x j).1 + (SixArm.inlet p c x j).2 = 𝟘 :=
    mass_zero_iff p c x false

def single (u z : C) : V p := preparePrefix p c u (fun _ => z) (s o)

theorem single_bank (u z : C) : SixArm.bank p c (single p c u z) = u :=
    (omega_prefix_realization p c u (fun _ => z) (s o)).1

theorem single_tape (u z : C) : SixArm.tape p c (single p c u z) = (fun _ => czero) :=
    (omega_prefix_realization p c u (fun _ => z) (s o)).2.1

theorem single_head (u z : C) : SixArm.inlet p c (single p c u z) o = z :=
    (omega_prefix_realization p c u (fun _ => z) (s o)).2.2.1 o (TreeN.lt_succ_self _)

theorem single_tail (u z : C) (j : TreeN) :
        SixArm.inlet p c (single p c u z) (s j) = czero :=
    (omega_prefix_realization p c u (fun _ => z) (s o)).2.2.2 (s j)
        (TreeN.succ_le_of_lt (TreeN.lt_succ_of_le (TreeN.zero_le _)))

theorem single_energy (u z : C) : W p (single p c u z) = D u + D z := by
    rw [single,← omegaHaarCompletion_pair_self,prefix_prepare_energy]
    change D u + (D z + 𝟘) = _
    rw [add_zero]

theorem single_score (u z : C) (d : Bool) (n : TreeN) :
        tally (weight d) (s n) (SixArm.inlet p c (single p c u z)) = weight d z := by
    induction n with
    | nil =>
        change tally (weight d) (s o) (SixArm.inlet p c (single p c u z)) = _
        rw [tally_last,single_head]
        exact add_zero _
    | cons l n ih =>
        cases l
        have h0 : weight d czero = 𝟘 := by
            apply (weight_zero_iff _ _).mpr
            cases d
            · exact zero_add _
            · change (𝟘 : F) + -𝟘 = 𝟘
              rw [neg_zero,zero_add]
        change tally (weight d) (s (s n)) (SixArm.inlet p c (single p c u z)) = _
        rw [tally_last,single_tail,h0,zero_add,ih]

theorem single_mass (u z : C) (d : Bool) :
        mass p c (single p c u z) d = weight d z := by
    apply TreeR.limit_unique (mass_limit p c _ d)
    intro k
    refine ⟨s o,?_⟩
    intro n hn
    cases n with
    | nil => exact False.elim (TreeN.not_lt_zero _ (TreeN.lt_of_succ_le hn))
    | cons l n =>
        cases l
        have hu := omegaRealConverges_constant (weight d z) k
        obtain ⟨j,hj⟩ := hu
        change tally (weight d) (s n) (SixArm.inlet p c (single p c u z)) ≤ weight d z + _ ∧
            weight d z ≤ tally (weight d) (s n) (SixArm.inlet p c (single p c u z)) + _
        rw [single_score]
        exact hj j (TreeN.le_refl j)


def packet (t : F) : C := (r84C_sqrtR (t*H), -r84C_sqrtR (t*H))

theorem packet_energy (t : F) (ht : 𝟘 ≤ t) : D (packet t) = t := by
    let a := r84C_sqrtR (t*H)
    have h : a*a = t*H := r84C_sqrtR_square _ (c109_mul_nonneg ht (TreeR.le_of_lt c109_half_pos))
    change a*a + (-a)*(-a) = t
    rw [neg_mul_neg,h,← left_distrib,c109_half_double,mul_one]

theorem packet_plus (t : F) : weight false (packet t) = 𝟘 :=
    (weight_zero_iff _ _).mpr (add_neg_cancel _)

theorem packet_minus (t : F) (ht : 𝟘 ≤ t) : weight true (packet t) = t := by
    have h : weight false (packet t) + weight true (packet t) = D (packet t) := split _
    rw [packet_plus,zero_add,packet_energy t ht] at h
    exact h

theorem unit_energy : D U = 𝟙 := by
    change (𝟙 : F)*𝟙 + 𝟘*𝟘 = 𝟙
    rw [one_mul,zero_mul,add_zero]

def state (t : F) : V p := single p c U (packet t)

theorem state_bank (t : F) : SixArm.bank p c (state p c t) = U :=
    single_bank p c U (packet t)

theorem state_tape (t : F) : SixArm.tape p c (state p c t) = (fun _ => czero) :=
    single_tape p c U (packet t)

theorem state_head (t : F) : SixArm.inlet p c (state p c t) o = packet t :=
    single_head p c U (packet t)

theorem state_tail (t : F) (j : TreeN) : SixArm.inlet p c (state p c t) (s j) = czero :=
    single_tail p c U (packet t) j

theorem state_plus (t : F) : mass p c (state p c t) false = 𝟘 :=
    (single_mass p c U (packet t) false).trans (packet_plus t)

theorem state_minus (t : F) (ht : 𝟘 ≤ t) : mass p c (state p c t) true = t :=
    (single_mass p c U (packet t) true).trans (packet_minus t ht)

theorem state_energy (t : F) (ht : 𝟘 ≤ t) : W p (state p c t) = 𝟙+t := by
    rw [state,single_energy,unit_energy,packet_energy t ht]

theorem realize (t : F) (ht : 𝟘 ≤ t) :
        ∃ x : V p, SixArm.bank p c x = U ∧ mass p c x false = 𝟘 ∧
        mass p c x true = t ∧ W p x = 𝟙+t :=
    ⟨state p c t,state_bank p c t,state_plus p c t,state_minus p c t ht,state_energy p c t ht⟩

end CNNA.NeighborWitness
