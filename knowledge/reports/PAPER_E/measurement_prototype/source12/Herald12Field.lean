import Herald12Core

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

def sourceCell (x : Bench p) := cell p r.c (r.T x.wire) r.z

theorem before_tap (x : H p) (t : TreeN) :
    cell p r.c (r.T (travel (routed p r.c r.T r.z r.a r.b) x t)) r.z =
    cell p r.c (travel r.T x (s t)) r.z := by
  let j := port r.z true r.b
  let k := port r.z false r.a
  have b := (incoming r.hh (off p r.c r.T j k) x t r.b).1
  have a := (incoming r.hh (off p r.c r.T j k) x t r.a).2
  have hj : j + -zN r.b = r.z := by
    change (r.z + zN r.b) + -zN r.b = r.z
    rw [add_assoc,add_neg_cancel,add_zero]
  have hk : k + zN r.a = r.z := by
    change (r.z + -zN r.a) + zN r.a = r.z
    rw [add_assoc,neg_add_cancel,add_zero]
  rw [hj] at b
  rw [hk] at a
  simp only [cell,probe,add_zero]
  exact Prod.ext b a

theorem actual_cell {t : TreeN} (ht : L t (variableBudget r.a r.b n d)) :
    sourceCell r (runAt r n d t) = cell p r.c (travel r.T (wire p r.c r.z n d) (s t)) r.z := by
  obtain ⟨m,hm⟩ := TreeN.exists_of_le ht
  rw [runAt,hm,CNNA.PaperERegeneration.realized]
  exact before_tap r _ _

theorem reading {t : TreeN} (ht : L (s t) (elapsed d (tick n))) :
    sourceCell r (runAt r n d t) = paddedStream d (w p Q n) (s t) := by
  rw [actual_cell r n d (TreeN.le_trans (TreeN.le_trans (TreeN.le_succ _) ht)
    (TreeN.le_add_left _ _)),wire]
  have he := shift_deliver r.hh r.z (paddedStream d (w p Q n)) o o ht
  simp only [TreeN.zero_add,TreeZ.ofN_zero,neg_zero,add_zero] at he
  exact he

theorem after {t : TreeN} (ht : L t (variableBudget r.a r.b n d)) (he : L (elapsed d (tick n)) t) :
    level r (runAt r n d t) = 𝟘 := by
  have hz := shift_delivered_out r.hh r.z (paddedStream d (w p Q n)) o o
    (TreeN.lt_of_succ_le (TreeN.PathLE.succ_le _ UnitChild.only he))
  simp only [TreeN.zero_add,TreeZ.ofN_zero,neg_zero,add_zero] at hz
  change power (sourceCell r _) = _
  rw [actual_cell r n d ht,wire]
  refine (congrArg power hz).trans ?_
  rw [power,czero,dose,zero_mul,zero_mul,zero_add]

end CNNA.PaperEHerald
