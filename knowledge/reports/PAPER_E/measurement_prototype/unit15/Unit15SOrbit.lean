import Unit15SLook
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink CNNA.PaperEPilot CNNA.PaperELive
open CNNA.PaperEAction (fourTicks)
namespace CNNA.PaperEUnit.Source
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "diff" => omegaHaarCompletion_difference
local notation "two" => s u
local notation "three" => s (s u)
local notation "four" => fourTicks
local notation "ZC" => ((𝟘,𝟘) : C)
set_option maxHeartbeats 670000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)
local notation "loop" => rotorAt m g K q n b

theorem hold_dark {i : TreeN} (hi : lt i n) (hd : cut i = false) (hK : 𝟘 ≤ K) :
    (loop (s i)).2 = (loop i).2 := by
  have hh := TreeR.mul_le_mul_of_nonneg_left hK (nonpositive hd)
  rw [mul_zero] at hh
  rw [loop_turn,debit]
  dsimp only
  rw [powered m g K (ready_turn m g K q n b hi),level_at m g K q n b hi,
      DotActiveDetector.fraction_zero hh,PaperEPilot.empty,withdraw,rotorAt,no_copy]
  dsimp only
  rw [r169Frame,omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add,p3gp_difference_zero_right]

theorem same_work (hn : lt four n) (hK : 𝟘 ≤ K) :
    (loop u).2 = PaperESource.start m q n ∧
    (loop four).2 = PaperESource.start m q n := by
  have h₃ := TreeN.lt_trans (TreeN.lt_succ_self three) hn
  have h₂ := TreeN.lt_trans (TreeN.lt_succ_self two) h₃
  have h₁ := TreeN.lt_trans (TreeN.lt_succ_self u) h₂
  have h₀ := TreeN.lt_trans (TreeN.lt_succ_self o) h₁
  have ha : (loop u).2 = PaperESource.start m q n := by
    change (loop (s o)).2 = _
    rw [hold_dark m g K q n b h₀ pilot_dark.1 hK,rotorAt,TreeN.mul_zero]
    rfl
  change _ ∧ (loop (s three)).2 = _
  rw [hold_dark m g K q n b h₃ pilot_dark.2.2.2 hK,
      hold_dark m g K q n b h₂ pilot_dark.2.2.1 hK,
      hold_dark m g K q n b h₁ pilot_dark.2.1 hK]
  exact ⟨ha,ha⟩

theorem observed_pilot {i : TreeN} (hi : lt i n) :
    (loop i).1.data = pilot p i := by
  rw [rotorAt,live_monitor]
  exact PaperEAction.data_eq m g K q n (TreeN.le_of_lt hi)

theorem lamp_matches {i : TreeN} (hi : lt i n) :
    level g K (loop i) = level g K (loaded m g q n i) := by
  rw [level_at m g K q n b hi]
  cases n with
  | nil => exact False.elim (TreeN.not_lt_zero i hi)
  | cons h n =>
    cases h
    change _ = lamp p g (contact p g K (bias p (pilot p i)) (V p g))
    rw [law,DotActiveDetector.lamp_fresh]
    rfl

theorem observed_output {i : TreeN} (hi : lt i n)
    (hw : (loop i).2 = PaperESource.start m q n) :
    pairOut m g K (loop i) = pairOut m g K (loaded m g q n i) := by
  have he : (loaded m g q n i).1.free ≠ [] := by
    cases n with
    | nil => exact False.elim (TreeN.not_lt_zero i hi)
    | cons h n => exact List.cons_ne_nil _ _
  rw [pairOut,pairOut,powered m g K (ready_turn m g K q n b hi),
    powered m g K he,lamp_matches m g K q n b hi,hw]
  rfl

theorem actual (hn : lt four n) (hK : 𝟘 ≤ K) (h4 : 𝟙 ≤ K*stimulus four) :
    (loop u).1.data = pilot p u ∧ (loop four).1.data = pilot p four ∧
    (loop u).2 = (loop four).2 ∧
    pairOut m g K (loop u) = ZC ∧ pairOut m g K (loop four) = q := by
  have h₁ := TreeN.lt_of_le_of_lt (show L u four from by decide +kernel) hn
  obtain ⟨hu,hv⟩ := same_work m g K q n b hn hK
  refine ⟨observed_pilot m g K q n b h₁,observed_pilot m g K q n b hn,hu.trans hv.symm,?_⟩
  rw [observed_output m g K q n b h₁ hu,observed_output m g K q n b hn hv]
  exact (equations m g K q n (TreeN.lt_of_le_of_lt (TreeN.zero_le _) hn) hK h4).2

end CNNA.PaperEUnit.Source
