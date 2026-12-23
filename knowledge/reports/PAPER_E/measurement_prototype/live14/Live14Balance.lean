import Live14Device
import Flow14Weight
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

theorem split_cost (p : N) (v : C) :
    (D (writePair p v two) + D (writePair p v (s two))) + D (remnant v) = D v := by
  have he := TreeR.add_le_add_right (-weight) (TreeR.le_of_lt weight_bounds.2)
  rw [add_neg_cancel] at he
  rw [fractional_cost,remnant,CNNA.Elastic.norm_scale,r84C_sqrtR_square _ he,
      mul_comm (D v),← right_distrib,add_comm 𝟙,← add_assoc,add_neg_cancel,zero_add,one_mul]

theorem local_balance (p : N) (b : TreeN) (x : Buffer) (v : C) :
    (waiting b (encode p b v x) + (D (x.1 u)+D (x.2 (s (s b))))) + D (remnant v) =
    waiting b x + D v := by
  dsimp only [waiting,encode]
  rw [add_add_add_comm,roll_cost,roll_cost,add_add_add_comm,
    add_comm (D (writePair p v two)+_),add_assoc,split_cost]

variable {a : TreeN → TreeN} {b n δ : TreeN} {f : TreeN → C} (h : Fires a b n δ f)
variable (p : N)
include h
theorem encoder_step (t : TreeN) :
    (waiting b (buffered p b f (s t)) + D (out p b f t)) + D (remnant (f t)) =
      waiting b (buffered p b f t) + D (f t) := by
  have hh := local_balance p b (buffered p b f t) (f t)
  rw [(port_values p b f t).1 _ (TreeN.le_refl _),(port_values p b f t).2 _ (TreeN.le_refl _),
    ← out_norm h] at hh
  exact hh

theorem encoder_total (t : TreeN) :
    let j := out p b f
    let loss := fun k => remnant (f k)
    waiting b (buffered p b f t) + (packetPair j j t + packetPair loss loss t) =
       packetPair f f t := by
  dsimp only
  induction t with
  | nil =>
    change waiting b blank + ((𝟘:F)+𝟘) = 𝟘
    rw [empty_rails,zero_add,zero_add]
  | cons c t ih =>
    cases c
    let j := out p b f
    let loss := fun k => remnant (f k)
    change waiting b (buffered p b f (s t)) +
       ((packetPair j j t + D (j t)) + (packetPair loss loss t + D (loss t))) =
       packetPair f f t + D (f t)
    rw [add_add_add_comm, add_comm (packetPair j j t + _),← add_assoc,← add_assoc _ (D (j t)) (D (loss t)),
        show waiting b (buffered p b f (s t)) + D (j t) + D (loss t) = _ from encoder_step h p t,
        add_assoc,add_comm (D (f t)),← add_assoc]
    exact congrArg (fun z => z + D (f t)) ih

end CNNA.PaperELive
