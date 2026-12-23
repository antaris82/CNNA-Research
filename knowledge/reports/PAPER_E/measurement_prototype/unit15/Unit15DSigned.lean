import Unit15DPositive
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
def responseOf (f : H p → H z → H q) (w : H z) (e : H q → H q → F) (t : F) :=
    let v := f (incoming r i t) w
    e v v

def SignedFits (age : TreeN) (y : F → F) (ε : F) :=
    y (-J) ≤ energy r i (-J) age + ε ∧ y J ≤ energy r i J age + ε ∧
    energy r i 𝟙 age ≤ y 𝟙 + ε

def five := (three + 𝟙) + (𝟙:F)

theorem signed_identity (f : H p → H z → H q) (hf : Joint f) (w : H z)
    (e : H q → H q → F) (he : Positive e) :
    let y := responseOf r i f w e
    y 𝟙 + three*y 𝟘 = three*y J + y (-J) := by
  have ha := shared (reflected r i) f hf w
  unfold Mid at ha
  dsimp only at ha
  rw [shift₀,shift₁,shiftJ] at ha
  exact test_identity he (shared (affine r i) f hf w) ha

theorem signed_bound (hk : 𝟘 ≤ r.K) (age : TreeN)
    (f : H p → H z → H q) (hf : Joint f) (w : H z)
    (e : H q → H q → F) (he : Positive e)
    {ε : F} (h : SignedFits r i age (responseOf r i f w e) ε) :
    energy r i 𝟙 age ≤ five*ε := by
  obtain ⟨hl,hm,hu⟩ := h
  have hd := dark r i hk (t:=-J) (by rw [half_reverse]; exact half_bound) age
  rw [hd,zero_add] at hl
  rw [(both_dark r i hk age).2,zero_add] at hm
  have ht := TreeR.le_of_lt (CNNA.Elastic.sum_pos
      (CNNA.Elastic.sum_pos (TreeR.zero_lt_one (K:=QStar)) TreeR.zero_lt_one) TreeR.zero_lt_one)
  change 𝟘 ≤ three at ht
  have h₀ : 𝟘 ≤ responseOf r i f w e 𝟘 := he.positive _
  have hid := signed_identity r i f hf w e he
  dsimp only at hid
  have h₁ := TreeR.add_le_add_left (responseOf r i f w e 𝟙) (r84C_mul_nonneg ht h₀)
  rw [add_zero,hid] at h₁
  have h₂ := TreeR.le_trans h₁ (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left ht hm) hl)
  rw [five,right_distrib,right_distrib,one_mul]
  exact TreeR.le_trans hu (TreeR.add_le_add_right ε h₂)

theorem signed_no_contact (hk : 𝟘 < r.K)
    (f : H p → H z → H q) (hf : Joint f) (w : H z)
    (e : H q → H q → F) (he : Positive e) :
    ¬ SignedFits r i o (responseOf r i f w e) 𝟘 := by
  intro h
  have hw := signed_bound r i (TreeR.le_of_lt hk) o f hf w e he h
  rw [mul_zero] at hw
  exact TreeR.not_lt_of_le hw (at_contact r i hk).2

theorem signed_immediate (hk : 𝟘 ≤ r.K) (hg : T ≤ r.K*P) (age : TreeN)
    (f : H p → H z → H q) (hf : Joint f) (w : H z)
    (e : H q → H q → F) (he : Positive e)
    {ε : F} (h : SignedFits r i age (responseOf r i f w e) ε) :
    𝟙 ≤ five*ε := by
  have hw := signed_bound r i hk age f hf w e he h
  rwa [immediate r i hk hg] at hw

theorem signed_after (hk : 𝟘 < r.K) (hκ : 𝟙 < r.κ) :
    ∃ n : TreeN, ∀ b : TreeN, ∀ f : H p → H z → H q, Joint f →
       ∀ (w : H z) (e : H q → H q → F), Positive e → ∀ ε : F,
       SignedFits r i (n+b) (responseOf r i f w e) ε → 𝟙 ≤ five*ε := by
  obtain ⟨n,hn⟩ := eventually r i hk hκ
  refine ⟨n,fun b f hf w e he ε h => ?_⟩
  have hw := signed_bound r i (TreeR.le_of_lt hk) (n+b) f hf w e he h
  rwa [hn b] at hw
end CNNA.PaperEUnit.Detector
