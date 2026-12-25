import H17AdjacentMean

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperEPrototype CNNA.PaperEPrototype.ReturnStep CNNA.PaperELag CNNA.PaperELagCoding
open CNNA.PaperELive CNNA.PaperELink CNNA.PaperETrigger CNNA.PaperEPilot CNNA.PaperESource CNNA.PaperEWindow
open CNNA.PaperEClock (Setup Scheduled)
open CNNA.PaperETrigger.Live (clean)
open CNNA.PaperEAngle CNNA.PaperELimit
open CNNA.SixArm (Site)
open LocalStar.Rootless.PortBridge

namespace CNNA.H17Statistics

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => c109Half
local notation "num" => (TreeR.natR : TreeN → F)
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

theorem lane_one (i : Bool) (k : TreeN) :
    lane i k = 𝟙 ↔ CNNA.PaperETemporal.pulse (feed i) k = u := by
    change num (CNNA.PaperETemporal.pulse (feed i) k) = 𝟙 ↔ _
    rw [← TreeR.natR_one]
    exact ⟨TreeR.natR_injective,congrArg num⟩

theorem lane_fires (p : N) (i : Bool) (k : TreeN) :
    lane i k = 𝟙 ↔ fires p ideal i (s k) :=
    (lane_one i k).trans (((limit_prototype p k).2.2 k (TreeN.le_refl k)).2 i).1.symm

theorem lane_binary (i : Bool) (k : TreeN) : lane i k = 𝟘 ∨ lane i k = 𝟙 := by
    rcases pulse_pair apparatus.out k with ⟨ha,hb⟩|⟨ha,hb⟩
    · cases i
      · exact Or.inr (by unfold lane; rw [ite_eq_right (by decide +kernel),ha,natR_one])
      · exact Or.inl (by unfold lane; rw [ite_eq_left (by decide +kernel),hb,natR_zero])
    · cases i
      · exact Or.inl (by unfold lane; rw [ite_eq_right (by decide +kernel),ha,natR_zero])
      · exact Or.inr (by unfold lane; rw [ite_eq_left (by decide +kernel),hb,natR_one])

theorem joint_one (i j : Bool) (k : TreeN) :
    joint i j k = 𝟙 ↔ lane i k = 𝟙 ∧ lane j (s k) = 𝟙 := by
    unfold joint
    rcases lane_binary i k with h|h <;> rcases lane_binary j (s k) with h'|h' <;> rw [h,h'] <;>
      simp only [zero_mul,mul_zero,one_mul,TreeR.zero_ne_one,false_and,and_false,true_and]

theorem joint_fires (p : N) (i j : Bool) (k : TreeN) :
    joint i j k = 𝟙 ↔ fires p ideal i (s k) ∧ fires p ideal j (s (s k)) := by
    rw [joint_one,lane_fires,lane_fires]

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN) (hk : ofQ (gain n) ≤ K)
variable (hc : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "monitor" => Prod.fst (system m g K ideal n n)
local notation "atRank" => date g monitor n hc
local notation "sizeN" => CNNA.PaperEPilot.tally g monitor n o hc
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)
local notation "dev" => instruments m g K r n b

include hk hc in
theorem installed_joint (hr : 𝟘 ≤ r.K) (hs : Scheduled r sizeN delay) (i j : Bool)
    (k : TreeN) (h : s (s (s k)) ≤ₚ sizeN) :
    joint i j k = 𝟙 ↔ rise r delay startAt dev i k ∧ rise r delay startAt dev j (s k) := by
    rw [joint_fires p i j k,instrument_eq]
    have ht := receivers m g K r n b hk hc hr
    exact and_congr (rise_iff r sizeN delay startAt _ ht hs i
        (TreeN.le_trans (TreeN.le_succ _) h)).symm
        (rise_iff r sizeN delay startAt _ ht hs j h).symm

end CNNA.H17Statistics
