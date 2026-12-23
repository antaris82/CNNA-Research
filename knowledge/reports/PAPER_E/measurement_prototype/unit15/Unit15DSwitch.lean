import Unit15DCell
import ConsolidatedR85.HaarEnergyNorm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
open CNNA.PaperEActivation CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperECapture
open CNNA.PaperFNativeSampling
open CNNA.PaperELive
namespace CNNA.PaperEUnit.Detector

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
local notation "P" => CNNA.PaperEActivation.price
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "bankOf" => CNNA.PaperECapture.bank
local notation "tapeOf" => CNNA.PaperERegeneration.tape
local notation "modeAt" => CNNA.PaperEPadding.mode
local notation "D" => omegaHaarCompletion_difference
local notation "R" => omegaHaarCompletion_reminimize
local notation "J" => c109Half
local notation "T" => (𝟙+𝟙:F)
local notation "Ready" => ffDRPPhaseReady
local notation "Rec" => ffDRPPhaseRecord
local notation "Q" => PE.one
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "norm" => r85D_energyNorm
variable {p q z : N}
variable (r : Setup p) (i : Bool)

def label (f : H p → H z → H q) (w : H z) (a : OmegaHaarAnchorIndex) (t : F) :=
    E q (R q a (f (incoming r i t) w))

def Fits (age : TreeN) (y : F → F) (ε : F) :=
    y 𝟘 ≤ energy r i 𝟘 age + ε ∧ y J ≤ energy r i J age + ε ∧
    energy r i 𝟙 age ≤ y 𝟙 + ε

def Joint (f : H p → H z → H q) :=
    ∀ a b c d, B q (f a c) (f b d) = B p a b + B z c d

theorem obstruction (hk : 𝟘 ≤ r.K) (age : TreeN)
    (f : H p → H z → H q) (hf : Joint f) (w : H z)
    (a : OmegaHaarAnchorIndex) {ε : F} (h : Fits r i age (label r i f w a) ε) :
    energy r i 𝟙 age ≤ (three*three+𝟙)*ε := by
  obtain ⟨hl,hm,hu⟩ := h
  obtain ⟨dl,dm⟩ := both_dark r i hk age
  rw [dl,zero_add] at hl
  rw [dm,zero_add] at hm
  exact error_floor (mid_projected (shared (affine r i) f hf w) a) hl hm hu

theorem no_exact_contact (hk : 𝟘 < r.K)
    (f : H p → H z → H q) (hf : Joint f) (w : H z)
    (a : OmegaHaarAnchorIndex) : ¬ Fits r i o (label r i f w a) 𝟘 := by
  intro h
  have he := obstruction r i (TreeR.le_of_lt hk) o f hf w a h
  rw [mul_zero] at he
  exact TreeR.not_lt_of_le he (at_contact r i hk).2

theorem uniform_after (hk : 𝟘 < r.K) (hκ : 𝟙 < r.κ) :
    ∃ n : TreeN, ∀ b : TreeN, ∀ f : H p → H z → H q, Joint f →
       ∀ (w : H z) (a : OmegaHaarAnchorIndex) (ε : F),
       Fits r i (n+b) (label r i f w a) ε → 𝟙 ≤ (three*three+𝟙)*ε := by
  obtain ⟨n,hn⟩ := eventually r i hk hκ
  refine ⟨n,fun b f hf w a ε h => ?_⟩
  have he := obstruction r i (TreeR.le_of_lt hk) (n+b) f hf w a h
  rwa [hn b] at he

theorem uniform_now (hk : 𝟘 ≤ r.K) (hg : T ≤ r.K*P) (age : TreeN)
    (f : H p → H z → H q) (hf : Joint f) (w : H z)
    (a : OmegaHaarAnchorIndex) {ε : F} (h : Fits r i age (label r i f w a) ε) :
    𝟙 ≤ (three*three+𝟙)*ε := by
  have he := obstruction r i hk age f hf w a h
  rwa [immediate r i hk hg] at he
end CNNA.PaperEUnit.Detector
