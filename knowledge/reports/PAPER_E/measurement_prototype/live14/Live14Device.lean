import Live14Stock
import Pulse14Cost
import Flow14Total
import Det14Transfer
import Link13Experiment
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
set_option maxHeartbeats 640000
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
open CNNA.PaperEHerald (tailAt)
open CNNA.PaperEPadding (mode clock_mono)
open CNNA.PaperERadar (emitted emptySlots)
local notation "two" => TreeN.two
local notation "block" => CNNA.PaperETrain.tick
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "ZC" => ((𝟘,𝟘) : C)
local notation "wave" => CNNA.PaperESpace.stream

open CNNA.PaperEActivation (Bench armEnergy)
open CNNA.PaperEPadding (variableBudget)
open CNNA.PaperEClock (runAt)

def remnant (x : C) := r179ComplexScale (r84C_sqrtR (𝟙 + -weight)) x

structure Device (p : N) where
  loop : TreeN → Coupled p
  rails : Buffer
  loss : H p
  stationPair : Bench p

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN)

def advance (b : TreeN) (x : Device p) : Device p :=
  let v := output m g K b x.loop
  ⟨drained m g K b x.loop, encode p b v x.rails, inject r x.loss (remnant v),
    receive r (launchPair b x.rails) x.stationPair⟩

def ready : Device p :=
  ⟨PaperELink.single (PaperELink.idle p) (system m g K ideal n o) o,blank,
    omegaHaarCompletion_zero p, PaperELive.idle r (reserve r n b)⟩

def runLive := travel (advance m g K r b) (ready m g K r n b)

local notation "live" => runLive m g K r n b
local notation "gen" => raw m g K n b
local notation "streaming" => out p b gen

def stations (t : TreeN) := (live t).stationPair
def sampleAt (t : TreeN) := launchPair b (live t).rails

theorem one_step (t : TreeN) : live (s t) = advance m g K r b (live t) := rfl

theorem factor (t : TreeN) :
    live t = ⟨supplyLine m g K ideal n b t, buffered p b gen t,
      beam r (fun j => remnant (gen j)) t, observe r streaming (reserve r n b) t⟩ := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    cases j
    rw [show (UnitChild.only::t : TreeN) = s t from rfl,one_step,ih,advance]
    dsimp only
    rw [transmit]
    rfl

theorem drive_live : stations m g K r n b = observe r streaming (reserve r n b) := by
  funext t
  rw [stations,factor]

theorem signed_output (t : TreeN) : sampleAt m g K r n b t = streaming t := by
  rw [sampleAt,factor]
  exact transmit p b gen t

theorem transit_time (i : Bool) (t : TreeN) :
    arrival r (beam r (sampleAt m g K r n b) (s (CNNA.PaperERadar.distance r i + t))) i =
      mode (sampleAt m g K r n b t) i := flown r _ i t

variable (hk : ofQ (gain n) ≤ K)
local notation "endMonitor" => Prod.fst (system m g K ideal n n)
variable (h : clean g (Prod.fst (system m g K ideal n n)) n o)
local notation "atRank" => date g endMonitor n h
local notation "sizeN" => CNNA.PaperEPilot.tally g endMonitor n o h
local notation "delay" => plan atRank b
local notation "startAt" => (divider b * atRank o + extra b)
include hk h

theorem receivers (hr : 𝟘 ≤ r.K) :
    Tracks r sizeN delay startAt (stations m g K r n b) := by
  have hs := source_schedule m g K n b hk h
  rw [drive_live]
  exact tracks r hr _ _ _ _ (startup_dark hs p) (fun t _ => waveform r hs t)
    _ (funded m g K n b hk h r)

theorem origin_sample (t : TreeN) (i : Bool) :
    mode (sampleAt m g K r n b (startAt+t)) i = emitted r sizeN delay i (s t) := by
  rw [signed_output]
  exact waveform r (source_schedule m g K n b hk h) t i

end CNNA.PaperELive
