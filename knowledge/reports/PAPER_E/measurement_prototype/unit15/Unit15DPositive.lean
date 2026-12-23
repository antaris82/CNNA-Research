import Unit15DSwitch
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
local notation "M" => PE.var (s (s (s o)))

structure Positive (f : H q → H q → F) : Prop where
  positive : ∀ a, 𝟘 ≤ f a a
  left : ∀ a b c, f (A q a b) c = f a c + f b c
  right : ∀ a b c, f a (A q b c) = f a b + f a c

theorem polarization {f : H q → H q → F} (h : Positive f)
    {a b c : H q} (he : A q a c = A q b b) :
    f c c = (f b b + f b b + -f b a) + (f b b + f b b + -f b a) +
       - (f a b + f a b + -f a a) := by
  have l (d : H q) : f c d = f b d + f b d + -f a d := by
    rw [← h.left,← he,h.left,add_comm (f a d),add_assoc,add_neg_cancel,add_zero]
  have r (d : H q) : f d c = f d b + f d b + -f d a := by
    rw [← h.right,← he,h.right,add_comm (f d a),add_assoc,add_neg_cancel,add_zero]
  rw [l,r,r]

theorem test_identity {f : H q → H q → F} (h : Positive f)
    {x : F → H q} (hp : Mid x) (hm : A q (x J) (x (-J)) = A q (x 𝟘) (x 𝟘)) :
    f (x 𝟙) (x 𝟙) + three*f (x 𝟘) (x 𝟘) =
       three*f (x J) (x J) + f (x (-J)) (x (-J)) := by
  rw [polarization h hp,polarization h hm,three]
  exact polyCheck_sound (lookup [f (x J) (x J),f (x 𝟘) (x 𝟘),f (x J) (x 𝟘),f (x 𝟘) (x J)])
    (show polyCheck
      ((X+X+ -W)+(X+X+ -W)+ -(M+M+ -Y)+(Q+Q+Q)*Y)
      ((Q+Q+Q)*X+((Y+Y+ -M)+(Y+Y+ -M)+ -(W+W+ -X))) = true from by decide +kernel)

def regional (q : N) (a : OmegaHaarAnchorIndex) (x y : H q) :=
  B q (R q a x) (R q a y)

theorem region_positive (q : N) (a : OmegaHaarAnchorIndex) : Positive (regional q a) := by
  constructor
  · intro x
    rw [regional,omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg _ _
  · intro x y w
    rw [regional,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_left]
    rfl
  · intro x y w
    rw [regional,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_right]
    rfl

theorem half_reverse : balance (-J) = balance J := by
  simp only [balance,PaperETrain.dose,neg_mul,mul_neg,neg_neg]

def shift (t : F) := J + -t

theorem shift₀ : shift 𝟘 = J := by rw [shift,neg_zero,add_zero]
theorem shift₁ : shift 𝟙 = -J := by
  rw [shift,← c109_half_double,neg_add,← add_assoc,add_neg_cancel,zero_add]
theorem shiftJ : shift J = 𝟘 := add_neg_cancel _

variable (r : Setup p) (i : Bool)
theorem reflected : Mid (fun t => incoming r i (shift t)) := by
  apply omegaHaarCompletion_pair_ext
  intro w
  dsimp only
  rw [shift₀,shift₁,shiftJ]
  unfold incoming
  rw [same_prefix r i (-J),same_prefix r i J]
  have proj (b : F) : B p w (atom p r.c r.z (feed i b u)) =
      b * B p w (atom p r.c r.z (rayMode i probe)) := by
    change B p w (atom p r.c r.z (rayMode i (b*probe))) = _
    cases i <;> simp only [atom,rayMode,Bool.false_eq_true,ite_false,ite_true,r169Frame,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      zero_mul,zero_add,add_zero,mul_assoc]
  simp only [PaperELive.inject,omegaHaarCompletion_pair_add_right,proj,neg_mul,zero_mul,add_zero]
  rw [add_add_add_comm,add_neg_cancel,add_zero]
end CNNA.PaperEUnit.Detector
