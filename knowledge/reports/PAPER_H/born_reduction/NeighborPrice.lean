import BornCriterion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.NeighborPrice

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Δ" => omegaHaarCompletion_difference
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open CNNA.BornLimit CNNA.BornAction CNNA.BornEffect CNNA.JointReduction
open CNNA.BornEscape CNNA.EarlyInlet CNNA.ReducedDecision
open CNNA.BornReadout CNNA.BornTerminal
local notation "Q" => r73HaarSqDist
open CNNA.BornApprox
local notation "J" => restrictInput
open CNNA.BornWindow
open CNNA.BornDistance CNNA.BornConclusion CNNA.NativeEuler
open CNNA.BornThreshold CNNA.BornClock

local notation "U" => r173RotationOne
local notation "r" => (Prod.snd limitMoment)
local notation "u" => AdjacentBeat.comparison

theorem reference (p : N) (c : TreeN → SixArm.Site) (n : TreeN → TreeN) (hn : LongWindow n) :
        let f := fun d i => SixArm.score p (c i) i (u i) (weight d)
            (SixArm.prepare p (c i) U) (i+n i)
        ConvergesTo (f false) ((𝟙+r)*H) ∧ ConvergesTo (f true) ((𝟙+ -r)*H) := by
    intro f
    obtain ⟨hl,hr⟩ := AdjacentBeat.actual_registers _ (enlarge (fun i => i) n hn)
    have h (i : TreeN) := SixArm.snapshot p (c i) i (u i) (SixArm.beat_unit i (s i)) U
        r173Rotation_one_unit (i+n i)
    exact ⟨change_limit hl (fun i => (h i).1),change_limit hr (fun i => (h i).2)⟩

theorem contrast_formula (a b : F) :
        a+(𝟙+r)*H + -(b+(𝟙+ -r)*H) = a + -b + r := by
    rw [neg_add,add_add_add_comm,← neg_mul,← right_distrib,neg_add,neg_neg,add_add_add_comm,
        add_neg_cancel,zero_add,right_distrib,← left_distrib,c109_half_double,mul_one]

theorem tie_iff (a b : F) : a + -b + r = 𝟘 ↔ b = a+r := by
    constructor
    · intro h
      have hh := congrArg (fun z => z+b) h
      rw [add_assoc,add_comm r b,← add_assoc,add_assoc a,neg_add_cancel,add_zero,zero_add] at hh
      exact hh.symm
    · intro h
      rw [h,neg_add,← add_assoc,add_neg_cancel,zero_add,neg_add_cancel]

theorem split_price (a b : F) (h : a + -b + r = 𝟘) : a+b = r + (a+a) := by
    rw [(tie_iff a b).mp h,← add_assoc,add_comm]

theorem minimum (a b : F) (ha : 𝟘 ≤ a) (h : a + -b + r = 𝟘) :
        r ≤ a+b ∧ (a+b = r ↔ a = 𝟘) := by
    rw [split_price a b h]
    constructor
    · have h1 := TreeR.add_le_add_left r (c109_add_nonneg ha ha)
      rw [add_zero] at h1
      exact h1
    constructor
    · intro hb
      have h1 := CRing.add_left_cancel (a := r) (hb.trans (add_zero r).symm)
      have h3 := TreeR.add_le_add_left a ha
      rw [add_zero,h1] at h3
      exact TreeR.le_antisymm h3 ha
    · intro hb
      rw [hb,zero_add,add_zero]

theorem plus_nonnegative (p : N) (c : SixArm.Site) (x : V p) :
        𝟘 ≤ mass p c x false := (mass_lub p c x false).1 o

theorem total_budget (p : N) (c : SixArm.Site) (x : V p) (hb : SixArm.bank p c x = U) :
        𝟙 + (mass p c x false+mass p c x true) ≤ W p x := by
    have h := StreamSynthesis.least_bound p c U (SixArm.inlet p c x) x hb rfl _ (mass_split p c x)
    rw [r173Rotation_one_unit,omegaHaarCompletion_pair_self] at h
    exact h

end CNNA.NeighborPrice
