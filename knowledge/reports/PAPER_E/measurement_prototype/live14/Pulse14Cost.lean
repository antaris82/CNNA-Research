import Pulse14Ledger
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

def control (v : Coupled p) := E p v.1.data + PaperETrigger.balance v.1

theorem control_fixed (v : Coupled p) : control (debit m g K v) = control v := by
  change control (tick m g K v) = control v
  rw [tick]
  split
  · rfl
  change E p (fire g (blade p) (bias p) K v.1).data +
    PaperETrigger.balance (fire g (blade p) (bias p) K v.1) = _
  rw [PaperETrigger.charge]
  have h : (fire g (blade p) (bias p) K v.1).data = blade p v.1.data := by
    rw [fire]
    split <;> rfl
  rw [h,← omegaHaarCompletion_pair_self,blade,omegaHaarCompletion_responseStep_pair,
      omegaHaarCompletion_pair_self]
  rfl

theorem control_base (p : N) : control (PaperELink.idle p) = 𝟘 := by
  change E p (PaperELink.idle p).2 + (𝟘 + 𝟘) = 𝟘
  rw [zero_body,zero_add,zero_add]

theorem control_start :
    control (system m g K q n o) = 𝟙 + num n * (𝟙+𝟙) := by
  change E p (port p 𝟙 𝟘) +
    PaperETrigger.balance (watch p g (blade p) (bias p) K (startPort p) n o) = _
  rw [← omegaHaarCompletion_pair_self,port_inner,one_mul,zero_mul,add_zero,stored_cost]

theorem control_total (t : TreeN) :
    sumSlots control (supplyLine m g K q n b t) (extra b) = 𝟙 + num n * (𝟙+𝟙) := by
  induction t with
  | nil =>
    exact (single_sum control (control_base p) (system m g K q n o) (extra b)).trans
      (control_start m g K q n)
  | cons h t ih =>
    cases h
    have hc := ledger_turn m g K b control (d:=𝟘) (supplyLine m g K q n b t)
      ((add_zero _).trans (control_fixed m g K _))
    rw [add_zero] at hc
    exact hc.trans ih

theorem full_source_total (hk : ofQ (gain n) ≤ K) (t : TreeN) :
    let f := fun j => output m g K b (supplyLine m g K q n b j)
    let x := supplyLine m g K q n b t
    sumSlots control x (extra b) + slots x (extra b) + packetPair f f t =
      𝟙 + num n * (𝟙+𝟙) + (m.charge*m.charge+num n)*D q := by
  dsimp only
  rw [add_assoc,control_total]
  exact congrArg (fun y => (𝟙 + num n * (𝟙+𝟙))+y) (source_total m g K q n b hk t)

end CNNA.PaperELive
