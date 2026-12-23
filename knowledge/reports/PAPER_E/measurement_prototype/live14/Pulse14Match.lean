import Pulse14Step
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

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (q : C) (n b : TreeN)

theorem agree_idle (c : Site) (p : N) :
    agrees c (PaperELink.idle p) (PaperELink.idle p) :=
  ⟨rfl,rfl,rfl,Prod.ext (omegaHaarCompletion_pair_zero_right _ _)
      (omegaHaarCompletion_pair_zero_right _ _)⟩

theorem agree_slot (hk : ofQ (gain n) ≤ K) (t j : TreeN) :
    agrees c (supplyLine m g K q n b t j) (circuit m g K q n b t j) := by
  induction t generalizing j with
  | nil =>
    change agrees c (PaperELink.single (PaperELink.idle p) (system m g K q n o) o j)
      (PaperELink.single (PaperELink.idle p) (system m g K q n o) o j)
    rw [PaperELink.single]
    split
    · exact ⟨rfl,rfl,rfl,tape_initial m q n o⟩
    exact agree_idle _ _
  | cons h t ih =>
    cases h
    change agrees c (shiftOnce (debit m g K) (PaperELink.idle p) (extra b)
       (supplyLine m g K q n b t) j)
      (shiftOnce (tick m g K) (PaperELink.idle p) (extra b) (circuit m g K q n b t) j)
    cases j with
    | nil => exact (one_debit m g K (ih _) (regular_slot m g K q n b hk t)).1
    | cons h j =>
      cases h
      rw [shiftOnce,shiftOnce]
      split
      · exact ih _
      exact agree_idle _ _

theorem agreement (hk : ofQ (gain n) ≤ K) (t : TreeN) :
    output m g K b (supplyLine m g K q n b t) = source m g K q n b t :=
  (one_debit m g K (agree_slot m g K q n b hk t (extra b))
     (regular_slot m g K q n b hk t)).2.1

theorem debit_balance (hk : ofQ (gain n) ≤ K) (t : TreeN) :
    let x := supplyLine m g K q n b t
    E p (supplyLine m g K q n b (s t) o).2 + D (output m g K b x) =
    E p (x (extra b)).2 :=
  (one_debit m g K (agree_slot m g K q n b hk t (extra b))
    (regular_slot m g K q n b hk t)).2.2

end CNNA.PaperELive
