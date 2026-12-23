import Flow14Capture
import Live14Samples

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
namespace CNNA.PaperELive

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)

open CNNA.PaperETrain CNNA.PaperETemporal CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
local notation "G" => ffDRPRecordGain apparatus u
local notation "two" => TreeN.two
local notation "D" => r173RotationNorm
local notation "twice" => ((𝟙 : F) + 𝟙)

theorem half_cancel {x y : F} (h : x*twice = y*twice) : x = y := by
    have hpos : (𝟘 : F) < twice := CNNA.Elastic.sum_pos TreeR.zero_lt_one TreeR.zero_lt_one
    apply TreeR.mul_left_cancel_of_apart (Or.inr hpos)
    rw [mul_comm _ x,mul_comm _ y,h]

theorem signed_row (p : N) (q : C) (k j : TreeN) :
    D (writePair p (turn q k) j)*twice =
      TrainLedger.price (token p q k j) false + TrainLedger.price (token p q k j) true := by
    rw [r173RotationNorm,right_distrib,add_comm]
    rfl

theorem pulse_cost (p : N) (q : C) (k : TreeN) :
    D (writePair p (turn q k) two) + D (writePair p (turn q k) (s two)) = G*capacity q := by
    have ha := prices p q k false
    have hb := prices p q k true
    dsimp only at ha hb
    apply half_cancel
    rw [right_distrib,signed_row,signed_row,ha.2.2.1,hb.2.2.1,ha.2.2.2,hb.2.2.2,
        ← left_distrib (ofQ earlyQ),← left_distrib (ofQ lateQ),← right_distrib,← ofQ_add,splitQ,ofQ_one,one_mul,
        ← left_distrib,sum_deposit,right_distrib,left_distrib,mul_one]

theorem ideal_cost (p : N) (k : TreeN) :
    D (writePair p (turn ideal k) two) + D (writePair p (turn ideal k) (s two)) = ofQ qGain := by
    rw [pulse_cost,ideal_unit,mul_one,site_gain.1]

theorem live_cost {a : TreeN → TreeN} {b n δ : TreeN} {f : TreeN → C} (h : Fires a b n δ f)
    (p : N) {k : TreeN} (hk : L (s k) n) :
    D (out p b f (δ+CNNA.PaperEHerald.lead (CNNA.PaperELink.plan a b) k)) +
    D (out p b f (δ+CNNA.PaperEHerald.tailAt (CNNA.PaperELink.plan a b) k)) = ofQ qGain := by
    rw [leading_out h p hk,trailing_out h p hk,ideal_cost]

def weight : F := G*c109Half

theorem fractional_cost (p : N) (v : C) :
    D (writePair p v two) + D (writePair p v (s two)) = D v*weight := by
    have e := pulse_cost p v o
    rw [turn_zero,capacity,← mul_assoc,mul_comm (G*c109Half)] at e
    exact e

theorem out_norm {a : TreeN → TreeN} {b n δ : TreeN} {f : TreeN → C} (h : Fires a b n δ f)
    (p : N) (t : TreeN) :
    D (out p b f t) = D (writePair p (line b f t u) two) +
      D (writePair p (line b f t (s (s b))) (s two)) := by
    have hz : D (𝟘,𝟘) = 𝟘 := by
        change (𝟘 : F)*𝟘+𝟘*𝟘 = 𝟘
        rw [zero_mul,zero_add]
    rcases no_overlap h t with he|hl
    · rw [out,mix,he,(silent_row p).1,hz,zero_add]
      dsimp only
      rw [zero_add,zero_add]
    rw [out,mix,hl,(silent_row p).2,hz,add_zero]
    dsimp only
    rw [add_zero,add_zero]

end CNNA.PaperELive
