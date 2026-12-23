import Pulse14Dark
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink
namespace CNNA.PaperELive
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
set_option maxHeartbeats 480000
set_option maxRecDepth 8192

open CNNA.PaperEPilot
open CNNA.PaperETrigger.Live (readFlag forced clean flagAt IsFlag bench identity_run)
open CNNA.PaperESync (Accepted)
open CNNA.PaperEClock (Setup period span span_eq paced adjust fixed_span coverage Scheduled)
open CNNA.PaperEHerald (lead distance ordinal aligned)
open CNNA.PaperEPadding (gaps)
local notation "four" => s (s (s u))
local notation "fiveN" => CNNA.PaperEPrototype.five
local notation "Mx" => TreeN.maxN
open CNNA.NullScreen (Lorentz)
open CNNA.PaperERadar (Echo backdate emitted record from_record)
open CNNA.PaperEClock (runAt pauseSum padded_rounds)
open CNNA.PaperEPadding (variableBudget)
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock

open PolyId
variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
local notation "subV" => omegaHaarCompletion_difference

set_option maxHeartbeats 850000 in
theorem switch_defect (x : H p) (d : F) :
    E p (switch m x d) + d*(𝟙 + -d)*E p (subV p x (step m x)) = E p x := by
  simp only [← omegaHaarCompletion_pair_self,switch,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,step_pair]
  rw [omegaHaarCompletion_pair_comm _ (step m x) x]
  let a := PE.var o
  let b := PE.var u
  let z := PE.var TreeN.two
  let w := PE.one + -z
  exact polyCheck_sound (lookup [B p x x,B p x (step m x),d]) (show polyCheck
    ((z*(z*a+w*b)+w*(z*b+w*a)) + z*w*((a+ -b)+ -(b+ -a))) a = true from by decide +kernel)

def level (g : FFLateralSite) (K : F) (x : Coupled p) :=
  readout g (fire g (blade p) (bias p) K x.1)

theorem powered {x : Coupled p} (hh : x.1.free ≠ []) :
    (tick m g K x).2 = switch m x.2 (level g K x) := by
  rw [tick]
  split
  · contradiction
  rfl

theorem actual_defect {x : Coupled p} (hh : x.1.free ≠ []) :
    let d := level g K x
    E p (debit m g K x).2 + D (tape p c (tick m g K x).2 o) +
      d*(𝟙 + -d)*E p (subV p x.2 (step m x.2)) = E p x.2 := by
  dsimp only [debit]
  rw [withdrawal_balance,powered m g K hh,switch_defect]

theorem partial_iff {x : Coupled p} (hh : x.1.free ≠ [])
    (hl : 𝟘 < level g K x) (hu : level g K x < 𝟙) :
    E p (debit m g K x).2 + D (tape p c (tick m g K x).2 o) = E p x.2 ↔
      x.2 = step m x.2 := by
  have he := actual_defect m g K hh
  dsimp only at he
  have hw : 𝟘 < 𝟙 + -level g K x := by
    have hh' := TreeR.add_lt_add_right (-level g K x) hu
    rwa [add_neg_cancel] at hh'
  have hz : E p (omegaHaarCompletion_zero p) = 𝟘 := zero_body p
  constructor
  · intro h
    rw [h] at he
    have hd := CRing.add_left_cancel (he.trans (CSR.add_zero _).symm)
    have hq := TreeR.mul_left_cancel_of_apart (Or.inr (TreeR.mul_pos hl hw))
       (hd.trans (mul_zero _).symm)
    apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    exact ((omegaHaarCompletion_energy_zero_iff p _).mp hq).trans
      ((omegaHaarCompletion_energy_zero_iff p _).mp hz).symm
  intro h
  rw [(omegaHaarCompletion_difference_zero_iff p _ _).mpr h,hz,mul_zero,add_zero] at he
  exact he

end CNNA.PaperELive
