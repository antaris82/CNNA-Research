import Det14Replay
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

def Mid (x : F → H p) := A p (x 𝟘) (x 𝟙) = A p (x J) (x J)

def Gram (x : F → H p) (v : F → H q) (e : F) :=
  ∀ a, B q (v a) (v 𝟘) = B p (x a) (x 𝟘) + e ∧
       B q (v a) (v J) = B p (x a) (x J) + e ∧
       B q (v a) (v 𝟙) = B p (x a) (x 𝟙) + e

theorem mid_output {x : F → H p} {v : F → H q} {e : F}
    (hx : Mid x) (h : Gram x v e) : Mid v := by
  let d := D q (A q (v 𝟘) (v 𝟙)) (A q (v J) (v J))
  have hz (a : F) : B q (v a) d = 𝟘 := by
    have test : B q (v a) (A q (v 𝟘) (v 𝟙)) = B q (v a) (A q (v J) (v J)) := by
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        (h a).1,(h a).2.2,(h a).2.1,add_add_add_comm,
        add_add_add_comm (B p (x a) (x J)),← omegaHaarCompletion_pair_add_right,
        ← omegaHaarCompletion_pair_add_right,hx]
    dsimp only [d]
    rw [omegaHaarCompletion_pair_difference_right,test,add_neg_cancel]
  apply (omegaHaarCompletion_difference_zero_iff _ _ _).mp
  apply omegaHaarNamedEnergyCompletion_pinned_injective q
  rw [omegaHaarCompletion_zero_pinned]
  apply (omegaHaarCompletion_energy_zero_iff _ _).mp
  change E q d = 𝟘
  rw [← omegaHaarCompletion_pair_self]
  change B q (D q _ _) d = 𝟘
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_left,hz,hz,hz,zero_add,neg_zero,zero_add]

theorem mid_projected {x : F → H p} (hx : Mid x) (a : OmegaHaarAnchorIndex) :
    Mid (fun t => R p a (x t)) := by
  unfold Mid
  rw [← omegaHaarCompletion_reminimize_add,← omegaHaarCompletion_reminimize_add,hx]

theorem mid_amplitude {x : F → H p} (hx : Mid x) :
    norm p (x 𝟙) ≤ norm p (x J) + norm p (x J) + norm p (x 𝟘) := by
  let neg := D p (omegaHaarCompletion_zero p) (x 𝟘)
  have he : x 𝟙 = A p (A p (x J) (x J)) neg := by
    rw [← hx]
    apply omegaHaarCompletion_pair_ext
    intro w
    dsimp only [neg]
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
        zero_add,add_right_comm,add_neg_cancel,zero_add]
  have hn : norm p neg = norm p (x 𝟘) := by
    unfold r85D_energyNorm
    dsimp only [neg]
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_zero_right,zero_add,zero_add,neg_neg,omegaHaarCompletion_pair_self]
  rw [he]
  have hd := r85D_energyNorm_triangle p (A p (x J) (x J)) neg
  rw [hn] at hd
  exact TreeR.le_trans hd (TreeR.add_le_add_right _ (r85D_energyNorm_triangle p _ _))

theorem shared {x : F → H p} (hx : Mid x)
    (f : H p → H z → H q)
    (h : ∀ a b c d, B q (f a c) (f b d) = B p a b + B z c d)
    (w : H z) : Mid (fun t => f (x t) w) :=
  mid_output (e:=B z w w) hx fun _ => ⟨h _ _ _ _, h _ _ _ _, h _ _ _ _⟩

def three : F := T+𝟙

theorem error_floor {x : F → H p} (hx : Mid x) {ε y : F}
    (h₀ : E p (x 𝟘) ≤ ε) (hh : E p (x J) ≤ ε) (h₁ : y ≤ E p (x 𝟙) + ε) :
    y ≤ (three*three+𝟙)*ε := by
  have hε := TreeR.le_trans (omegaHaarCompletion_energy_nonneg p _) h₀
  have h := r85D_sqrt_mono _ ε (omegaHaarCompletion_energy_nonneg p _) hε hh
  have g := r85D_sqrt_mono _ ε (omegaHaarCompletion_energy_nonneg p _) hε h₀
  have hs := TreeR.le_trans (mid_amplitude hx) (TreeR.add_le_add (TreeR.add_le_add h h) g)
  have he : norm p (x 𝟙) ≤ three * r84C_sqrtR ε := by
    rw [three,right_distrib,right_distrib,one_mul]
    exact hs
  have hp := r85D_energyNorm_nonneg p (x 𝟙)
  have m : norm p (x 𝟙) * norm p (x 𝟙) ≤ three * r84C_sqrtR ε * (three * r84C_sqrtR ε) := TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left hp he)
    (by rw [mul_comm (norm p (x 𝟙))]; exact TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans hp he) he)
  rw [r85D_energyNorm_square,mul_mul_mul_comm,r84C_sqrtR_square _ hε] at m
  rw [right_distrib,one_mul]
  exact TreeR.le_trans h₁ (TreeR.add_le_add_right ε m)

end CNNA.PaperEUnit.Detector
