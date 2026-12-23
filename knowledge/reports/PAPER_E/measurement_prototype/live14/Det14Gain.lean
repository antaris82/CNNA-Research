import Det14Rows
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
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
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "S" => ffPairedLateralStep
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "Y" => CNNA.PaperEClock.inlet
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode

open CNNA.PaperEService CNNA.PaperETrain CNNA.PaperEEmpty
open CNNA.PaperEPrototype (ideal crossing)
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "orbitOf" => CNNA.PaperERegeneration.orbit
local notation "dosed" => CNNA.PaperEEmpty.received
local notation "dst" => CNNA.PaperEEmpty.station
local notation "uniform" => CNNA.PaperEActivation.Spaced

theorem immediate_schedule (n : TreeN) (hg : PaperEClock.gain r) (hκ : 𝟙 ≤ r.κ)
    (hs : uniform ideal r.K n) (d : TreeN → TreeN) : Scheduled r n d := by
  apply sufficient_variable r n d hg
  intro i
  have hc : Captures p r.c ideal n (routed p r.c r.T r.z r.a r.b) r.z i (path r.a r.b i) := by
    apply capture r.hh
    cases i
    · exact simultaneous ideal n r.hh r.z false r.a
    · exact simultaneous ideal n r.hh r.z true r.b
  exact immediate_rows hc hκ hs r.g _

theorem fast_gain (n : TreeN) :
    ∃ a : TreeN, ∀ b : TreeN, L a b → ∀ {p : N} (r : Setup p), 𝟙 ≤ r.κ →
      let r' := {r with K := num b}
      PaperEClock.gain r' ∧ ∀ d, Scheduled r' n d := by
  obtain ⟨c,hc⟩ := PaperEActivation.finite_gain n
  obtain ⟨e,he⟩ := PaperEActivation.enough price_pos
  refine ⟨TreeN.maxN c e,fun b hb _ r hκ => ?_⟩
  have hs := hc b (TreeN.le_trans (TreeN.le_maxN_left _ _) hb)
  have hl : num e ≤ num b := (TreeR.natR_le_iff e b).1 (TreeN.le_trans (TreeN.le_maxN_right _ _) hb)
  have hm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) hl
  rw [mul_comm,mul_comm P (num b)] at hm
  let r' := {r with K := num b}
  have hg : PaperEClock.gain r' := ⟨hs.1,TreeR.le_trans (TreeR.le_of_lt he) hm⟩
  exact ⟨hg,immediate_schedule r' n hg hκ hs⟩

end CNNA.PaperELive
