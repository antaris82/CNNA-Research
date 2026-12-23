import Clock11Pair
import Link13Record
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

theorem immediate_margin {K x y : F} {j : TreeN} (hk : 𝟘 ≤ K)
    (hs : LocalGate.Spec P y j x) (hx : 𝟙 ≤ K*x) (m : TreeN) :
    y ≤ (num m+𝟙)*P ∨ 𝟙 ≤ K*(y + -((num m+𝟙)*P)) := by
  have monotone {a b : TreeN} (h : L a b) : num a*P ≤ num b*P := by
    rw [mul_comm,mul_comm (num b)]
    exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt price_pos) ((TreeR.natR_le_iff _ _).1 h)
  rw [← hs.1]
  rcases TreeN.le_or_lt j m with hl|hl
  · left
    rw [right_distrib,one_mul]
    exact TreeR.add_le_add (monotone hl) (TreeR.le_of_lt hs.2.2)
  · right
    have le := monotone (TreeN.succ_le_of_lt hl)
    rw [nextNum] at le
    have eq := TreeR.add_le_add_right (-((num m+𝟙)*P)) (TreeR.add_le_add_right x le)
    rw [add_right_comm ((num m+𝟙)*P),add_neg_cancel,zero_add] at eq
    exact TreeR.le_trans hx (TreeR.mul_le_mul_of_nonneg_left hk eq)

theorem wait_lit (g : FFLateralSite) (κ : F) (t : TreeN) :
    orbitOf p g κ (Rec p g (s o)) t = Rec p g (s t) := by
  induction t with
  | nil => rfl
  | cons c t ih =>
    cases c
    rw [PaperERegeneration.orbit,ih,renew,contact_old]
    rfl

theorem passes (g : FFLateralSite) {κ K y : F} (hκ : 𝟙 ≤ κ) (m d : TreeN)
    (h : y ≤ (num m+𝟙)*P ∨ 𝟙 ≤ K*(y + -((num m+𝟙)*P))) :
    testRow p g κ K y m d := by
  cases d with
  | nil => exact h
  | cons c d =>
    rw [testRow]
    rcases h with hc|hw
    · exact Or.inl hc
    right
    rw [contact_fire p g _ _ hw,wait_lit,lamp_record,mul_one]
    exact hκ

end CNNA.PaperELive
