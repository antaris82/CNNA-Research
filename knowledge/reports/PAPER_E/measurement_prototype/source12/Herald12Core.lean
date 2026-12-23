import Clock11Gate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion CNNA.PaperEService CNNA.PaperEPadding
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
open CNNA.PaperFOutletLimit CNNA.PaperELimit CNNA.PaperETracking CNNA.PaperEEmpty
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperEAlgorithm
open CNNA.PaperEClock
namespace CNNA.PaperEHerald

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "Q" => CNNA.PaperEPrototype.ideal
local notation "L" => TreeN.PathLE
local notation "U" => r173RotationOne
local notation "P" => CNNA.PaperEActivation.price
local notation "elapsed" => CNNA.PaperEPadding.clock
local notation "zN" => TreeZ.ofN
local notation "w" => CNNA.PaperESpace.stream
local notation "G" => ffDRPRecordGain apparatus u
local notation "D" => ffDRPRecordCoordinates

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} (r : Setup p) (n : TreeN) (d : TreeN → TreeN)

def early : F := ofQ earlyQ * P
def late : F := ofQ lateQ * P

def lead (d : TreeN → TreeN) (k : TreeN) := elapsed d (s (s (tick k)))
def tailAt (d : TreeN → TreeN) (k : TreeN) := elapsed d (s (s (s (tick k))))

def power (v : C) := dose v.1 + dose v.2
def level (x : Bench p) := power (cell p r.c (r.T x.wire) r.z)

theorem early_pos : 𝟘 < early :=
  CNNA.PaperETrain.early_gain

theorem early_late : early < late := by
  have sq : (𝟘 : QStar) < qc*qc := mul_self_pos (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel))
  have sm : qc*qc < (𝟙 : QStar) := by decide +kernel
  have lt := TOField.mul_lt_mul_of_pos_left sq sm
  rw [mul_one] at lt
  have cmp : earlyQ < lateQ := by
    have g := TOField.mul_lt_mul_of_pos_right splitQ_pos.2 (TOField.lt_trans lt sm)
    rw [one_mul] at g
    exact g
  rw [early,late,mul_comm _ P,mul_comm _ P]
  exact TreeR.mul_lt_mul_of_pos_left price_pos (ofQ_lt_ofQ cmp)

theorem level_sum : early + late = P := by
  rw [early,late,← right_distrib,← ofQ_add,splitQ,ofQ_one,one_mul]

end CNNA.PaperEHerald
