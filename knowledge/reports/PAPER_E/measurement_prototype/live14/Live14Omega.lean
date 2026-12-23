import Live14Tags
import Live14Total
import Flow14Lift
import Det14Record
import Pulse14Sharp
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

structure Apparatus (p : N) where
  driver : TreeN → Coupled p
  paths : LiftBuffer p
  spare : H p
  pair : Bench p

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN)

def embed (x : Device p) : Apparatus p := ⟨x.loop,lift r x.rails,x.loss,x.stationPair⟩

def updateAll (b : TreeN) (x : Apparatus p) : Apparatus p :=
  let v := output m g K b x.driver
  ⟨drained m g K b x.driver,liftEncode r b v x.paths,inject r x.spare (remnant v),
    receive r (liftLaunch r b x.paths) x.pair⟩

def prepareAll : Apparatus p :=
  ⟨PaperELink.single (PaperELink.idle p) (system m g K ideal n o) o,liftBlank p,
    omegaHaarCompletion_zero p,PaperELive.idle r (reserve r n b)⟩

def whole := travel (updateAll m g K r b) (prepareAll m g K r n b)

local notation "dev" => whole m g K r n b
local notation "live" => runLive m g K r n b

def account (b : TreeN) (x : Apparatus p) :=
  (sumSlots control x.driver (extra b) + slots x.driver (extra b)) +
  (liftWaiting b x.paths + (E p x.pair.wire + E p x.spare)) +
  (armEnergy p x.pair false + armEnergy p x.pair true)

def instruments (t : TreeN) := (dev t).pair
def emittedPair (t : TreeN) := liftLaunch r b (dev t).paths
def portRead (t : TreeN) := CNNA.PaperEHerald.power (emittedPair m g K r n b t)

theorem lockstep (x : Device p) :
    updateAll m g K r b (embed r x) = embed r (advance m g K r b x) := by
  dsimp only [updateAll,embed,advance]
  rw [lift_encode,lift_launch]

theorem same_run (t : TreeN) : dev t = embed r (live t) := by
  induction t with
  | nil =>
    change prepareAll m g K r n b = embed r (ready m g K r n b)
    dsimp only [prepareAll,ready,embed]
    rw [lift_blank]
  | cons h t ih =>
    cases h
    change updateAll m g K r b (dev t) = embed r (live (s t))
    rw [ih,lockstep,one_step]

theorem output_eq (t : TreeN) : emittedPair m g K r n b t = sampleAt m g K r n b t := by
  rw [emittedPair,same_run,embed]
  exact lift_launch r b _

theorem levels_eq : portRead m g K r n b = portPower m g K r n b := by
  funext t
  rw [portRead,output_eq,portPower]

theorem instrument_eq : instruments m g K r n b = stations m g K r n b := by
  funext t
  rw [instruments,same_run]
  rfl

theorem no_packets (t j a : TreeN) : tape p c ((dev t).driver j).2 a = ZC := by
  rw [same_run]
  exact tape_dark m g K r n b t j a

theorem pilot_read (i : TreeN) :
    ((dev (divider b*i)).driver o).1 = (system m g K ideal n i).1 := by
  rw [same_run]
  exact monitor_equal m g K r n b i

theorem total (hk : ofQ (gain n) ≤ K) (t : TreeN) :
    account b (dev t) =
       (𝟙 + num n * (𝟙+𝟙) + (m.charge*m.charge+num n)*D ideal) +
       (num (reserve r n b)*(𝟙+𝟙) + num (reserve r n b)*(𝟙+𝟙)) := by
  rw [same_run,account,embed]
  dsimp only
  rw [lift_waiting]
  exact closed_balance m g K r n b hk t

theorem balanced_run (hk : ofQ (gain n) ≤ K) (t : TreeN) :
    account b (dev (s t)) = account b (dev t) :=
  (total m g K r n b hk (s t)).trans (total m g K r n b hk t).symm

theorem sharp_debit (hp : 𝟘 < K) :
    (∀ t, E p ((dev (s t)).driver o).2 + D (output m g K b (dev t).driver) =
          E p ((dev t).driver (extra b)).2) ↔ ofQ (gain n) ≤ K := by
  simp only [same_run,embed,factor]
  apply debit_iff_gain m g K ideal n b _ hp
  rw [ideal_unit]
  exact fun e => TreeR.lt_irrefl _ (e ▸ (TreeR.zero_lt_one (K:=QStar)))

end CNNA.PaperELive
