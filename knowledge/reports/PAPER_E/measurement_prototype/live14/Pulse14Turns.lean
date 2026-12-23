import Pulse14Loss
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

open CNNA.DotActiveDetector (fraction fraction_strict fraction_ge_response clamp_dominates)
variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)

def rotorAt (i : TreeN) := supplyLine m g K q n b (divider b*i) o
def balanced (x : Coupled p) :=
  E p (debit m g K x).2 + D (tape p c (tick m g K x).2 o) = E p x.2

def faithful :=
  ∀ t, balanced m g K (supplyLine m g K q n b t (extra b))

local notation "atSlot" => rotorAt m g K q n b
theorem loop_shift (t j : TreeN) (hj : L j (extra b)) :
    supplyLine m g K q n b (t+j) j = supplyLine m g K q n b t o := by
  induction j with
  | nil =>
    change supplyLine m g K q n b (t+o) o = _
    rw [TreeN.add_zero]
  | cons h j ih =>
    cases h
    change supplyLine m g K q n b (t+s j) (s j) = _
    rw [TreeN.add_succ]
    change (if L (s j) (extra b) then supplyLine m g K q n b (t+j) j
      else PaperELink.idle p) = _
    change L (s j) (extra b) at hj
    rw [ite_eq_left hj]
    exact ih (TreeN.le_trans (TreeN.le_succ _) hj)

theorem loop_turn (i : TreeN) : atSlot (s i) = debit m g K (atSlot i) := by
  rw [rotorAt,← next_gate]
  change debit m g K (supplyLine m g K q n b (divider b*i + extra b) (extra b)) = _
  rw [loop_shift m g K q n b _ _ (TreeN.le_refl _)]
  rfl

theorem each_turn (hf : faithful m g K q n b) (i : TreeN) :
    balanced m g K (atSlot i) := by
  have hh := hf (divider b*i + extra b)
  rw [loop_shift m g K q n b _ _ (TreeN.le_refl _)] at hh
  exact hh

theorem ready_turn {i : TreeN} (hi : lt i n) : (atSlot i).1.free ≠ [] := by
  rw [rotorAt,live_monitor,independent m g K q (TreeN.le_of_lt hi),supply,free_iff]
  exact TreeN.succ_le_of_lt hi

theorem level_at {i : TreeN} (hi : lt i n) :
    level g K (atSlot i) = fraction (K*stimulus i) := by
  rw [← PaperEPilot.weight m g K q hi,update m g K q hi
    (independent m g K q (TreeN.le_of_lt hi)),level,rotorAt,live_monitor,
    independent m g K q (TreeN.le_of_lt hi)]
  rfl

theorem necessary {x : Coupled p} {i : TreeN} (hk : 𝟘 < K)
    (hc : cut i = true) (hh : x.1.free ≠ []) (hv : level g K x = fraction (K*stimulus i))
    (hf : balanced m g K x) (hm : x.2 ≠ step m x.2) : 𝟙 ≤ K*stimulus i := by
  apply TreeR.le_of_not_lt
  intro hl
  have hs : 𝟘 < stimulus i := by
    rw [signal_exact,← ofQ_zero]
    exact ofQ_lt_ofQ (PaperEPilot.positive hc)
  have he : 𝟘 < level g K x := by
    rw [hv]
    exact TreeR.lt_of_lt_of_le (TreeR.mul_pos hk hs)
      (TreeR.le_trans (clamp_dominates (TreeR.le_of_lt hl)) (fraction_ge_response _))
  have hu : level g K x < 𝟙 := by rw [hv]; exact fraction_strict hl
  exact hm ((partial_iff m g K hh he hu).mp hf)

end CNNA.PaperELive
