import Live14Balance
import Flow14End
import Det14Freeze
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

open CNNA.PaperEActivation (armEnergy)
def stock {p : N} (b : TreeN) (x : Device p) :=
  (sumSlots control x.loop (extra b) + slots x.loop (extra b)) +
  (waiting b x.rails + (E p x.stationPair.wire + E p x.loss)) +
  (armEnergy p x.stationPair false + armEnergy p x.stationPair true)

variable {p : N} {c : Site} (m : Machine p c) (g : FFLateralSite) (K : F)
variable (r : Setup p) (n b : TreeN) (hk : ofQ (gain n) ≤ K)
local notation "live" => runLive m g K r n b
local notation "gen" => raw m g K n b
local notation "streaming" => out p b gen
local notation "l₀" => reserve r n b
include hk

theorem field_total (t : TreeN) :
    E p (observe r streaming l₀ t).wire = packetPair streaming streaming t := by
  rcases TreeN.le_or_lt l₀ t with hl|hl
  · have hs : L (endAt n b) l₀ := TreeN.le_add_left _ _
    have he := charge_fixed m g K n b hk (TreeN.le_trans hs hl)
    obtain ⟨j,hj⟩ := TreeN.exists_of_le hl
    rw [he,hj,frozen_wire,caught_energy,charge_fixed m g K n b hk hs]
  obtain ⟨a,ha⟩ := TreeN.exists_of_le (TreeN.le_of_lt hl)
  rw [ha,actual_receiver]
  exact caught_energy r streaming t

theorem closed_balance (t : TreeN) :
    stock b (live t) =
       (𝟙 + num n * (𝟙+𝟙) + (m.charge*m.charge+num n)*D ideal) +
       (num l₀*(𝟙+𝟙) + num l₀*(𝟙+𝟙)) := by
  obtain ⟨h,_,_⟩ := recover_rows m g K ideal n hk
  have hh := encoder_total (source_schedule m g K n b hk h) p t
  dsimp only at hh
  rw [stock,factor]
  dsimp only
  rw [local_finite,local_finite,field_total m g K r n b hk,wire_energy,hh]
  exact congrArg (fun v => v + (num l₀*(𝟙+𝟙) + num l₀*(𝟙+𝟙)))
    (full_source_total m g K ideal n b hk t)

theorem conserved_live (t : TreeN) :
    stock b (live (s t)) = stock b (live t) :=
  (closed_balance m g K r n b hk (s t)).trans (closed_balance m g K r n b hk t).symm

end CNNA.PaperELive
