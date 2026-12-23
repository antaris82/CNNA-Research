import Flow14Prices
import Live14Wave
import Det14Drive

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
open CNNA.PaperELink
local notation "G" => ffDRPRecordGain apparatus u
local notation "D" => r173RotationNorm
local notation "twice" => ((𝟙 : F) + 𝟙)
local notation "E" => omegaHaarCompletion_energy
local notation "elapsed" => CNNA.PaperEPadding.clock

theorem dosimetry (f : TreeN → C) (t : TreeN) :
    E p (caught r f t)*twice =
      counted r f false (distance r false+t) + counted r f true (distance r true+t) := by
    rw [caught_energy]
    induction t with
    | nil =>
        have hx (i : Bool) : counted r f i (distance r i+o) = 𝟘 :=
            counted_before r f i o (fun t ht => False.elim (TreeN.not_lt_zero t ht)) (TreeN.le_refl _)
        change (𝟘 : F)*twice = counted r f false (distance r false+o) + counted r f true (distance r true+o)
        rw [hx,hx,zero_mul,zero_add]
    | cons h t ih =>
        cases h
        change packetPair f f (UnitChild.only :: t)*twice =
          counted r f false (distance r false+s t) + counted r f true (distance r true+s t)
        rw [packetPair,right_distrib,ih,right_distrib,TreeN.add_succ,TreeN.add_succ,counted_step,
            counted_step,flown,flown,add_add_add_comm (dose _) (counted _ _ _ _),add_comm (counted _ _ _ _ + _) _,
            add_comm ((f t).1*(f t).1*twice)]
        rfl

theorem prefix_charge {a : TreeN → TreeN} {b n δ : TreeN} {f : TreeN → C}
    (h : Fires a b n δ f) {k : TreeN} (hk : L k n) :
    E p (caught r (out p b f) (δ+elapsed (plan a b) (tick k))) = num k*G := by
    let d := plan a b
    have hc (i : Bool) : counted r (out p b f) i (distance r i+(δ+elapsed d (tick k))) =
        inputAt r (snapshot r n d i k) i := by
        rw [counted_post r (out p b f) n d i δ (startup_dark h p) _ (fun t _ => waveform r h t i)]
        exact (stored_input r n d i (saved r n d hk i)).symm
    have hb := (both_read r n d hk CNNA.PaperEScreen.cycleAxes id).2
    rw [CNNA.PaperEScreen.total,ideal_unit,mul_one,left_distrib] at hb
    apply PaperELive.half_cancel
    rw [dosimetry,hc,hc,left_distrib,mul_one]
    exact hb

end CNNA.PaperELive
