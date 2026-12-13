import LocalStar.FiveNonSquare
import TreeAnalysis.FoundationsClosure
import Rootless_Global.G565HaarResponseIteration
import Rootless_Global.G637HaarRotationCoordinates
import ConsolidatedR96.P55Closed
import Rootless_Global.G568HaarResponseCovariance
import Rootless_Ends.H1cForwardSeparation
import Rootless_Global.G0tPrimitiveEdgeCut
import Rootless_Global.G569HaarAngleCompression
import LocalStar.PolyIdentity
import Rootless_Global.G590HaarConcreteNormalizerBridge
import Rootless_Global.G420IntrinsicShiftedHaarMode
import Rootless_Global.G573HaarAngleSpectralDefect
import Rootless_Global.G657HaarHolonomyLieOperatorConnection
import Rootless_Global.G615HaarPolarFrameTransport
import Rootless_Global.G572HaarSpectralCliffordPlane
import ConsolidatedRun2.B05DoubledResponseAction
import Rootless_Global.G604MarkedShellRationalRotor
import Rootless_Global.G564HaarReversibleResponseStep
import Rootless_Global.G0dPrimitiveTranslation
import Rootless_Global.G735GreenMedianReconstruction
import Rootless_Global.G440SelectedConeLaminarity
import Rootless_Global.G249ResponseClockVersusHeight
import Rootless_Global.G581HaarReflectionTwistedPair
import ConsolidatedR84.SqrtTotal
import Rootless_Global.G457HaarCommonCutDtN
import LocalStar.NormalFormCompatibility

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground

abbrev r228Q (b : TreeN) : TreeN := TreeN.succ (TreeN.succ (TreeN.succ b))

def r228QFirst (b : TreeN) : Child (r228Q b) := Child.first (TreeN.zero_lt_succ _)

def r228QSecond (b : TreeN) : Child (r228Q b) :=
  omegaHaarStageChildIncl TreeN.zero (TreeN.succ b) (TreeN.zero_le _)
    (Child.second (TreeN.lt_succ_self TreeN.one))

def r228QScale (b n : TreeN) : QStar :=
  eps (K := QStar) n * inv (((𝟙 + 𝟙) + (𝟙 + 𝟙)) * natCast (TreeN.succ (TreeN.succ b)))

def r228QConstant (b : TreeN) : QStar :=
  inv ((𝟙 + 𝟙) * natCast (TreeN.succ (TreeN.succ b)))

def r228QTable (b n : TreeN) : OmegaFiniteSectorAmplitude (TreeN.succ b) :=
  fun c => -((𝟙 + 𝟙) * r228QScale b n) +
    FinSum.delta (r228QFirst b) (natCast (r228Q b) * r228QScale b n) c +
    FinSum.delta (r228QSecond b) (natCast (r228Q b) * r228QScale b n) c

def r228QAmplitude (b n : TreeN) : TreeN → QStar :=
  omegaFiniteSectorAmplitudeExtend (TreeN.succ b) (r228QTable b n)

theorem r228_q_table_balanced (b n : TreeN) :
    FinSum.sumC (r228Q b) (r228QTable b n) = 𝟘 := by
  unfold r228QTable
  simp only [FinSum.sumC_add, LocalStar.sumC_const, FinSum.sumC_delta]
  simp only [mul_neg, right_distrib, one_mul, left_distrib, add_assoc, neg_add_cancel]

theorem r228_q_amplitude_balanced (b n : TreeN) :
    FinSum.sumC (r228Q b) (fun c => r228QAmplitude b n c.idx) = 𝟘 := by
  have he : (fun c : Child (r228Q b) => r228QAmplitude b n c.idx) = r228QTable b n :=
    omegaFiniteSectorAmplitudeTable_extend (TreeN.succ b) (r228QTable b n)
  rw [he]
  exact r228_q_table_balanced b n

def r228QChild (b : TreeN) : Child (TreeN.succ TreeN.one) → Child (r228Q b) :=
  omegaHaarStageChildIncl TreeN.zero (TreeN.succ b) (TreeN.zero_le _)

def r228QWord (b : TreeN) : Word (Child (TreeN.succ TreeN.one)) → Word (Child (r228Q b)) :=
  ArityEmbedding.mapWord (r228QChild b)

theorem r228_q_word_injective (b : TreeN) (u v : Word (Child (TreeN.succ TreeN.one)))
    (h : r228QWord b u = r228QWord b v) : u = v := by
  exact ArityEmbedding.mapWord_injective (f := r228QChild b)
    (fun c d hc => by
      have h' := congrArg Child.idx hc
      exact Child.ext h') h

theorem r228_q_word_depth (b : TreeN) (w : Word (Child (TreeN.succ TreeN.one))) :
    Word.depth (r228QWord b w) = Word.depth w := ArityEmbedding.depth_mapWord _ _

def r228QLayerWords (b n : TreeN) : List (Word (Child (r228Q b))) :=
  mapL (r228QWord b) (omegaSectorWords (TreeN.succ TreeN.one) n)

theorem r228_q_layer_words_nodup (b n : TreeN) : NodupL (r228QLayerWords b n) :=
  sectorNodupMap _ _ (r228_q_word_injective b) (omegaSectorWords_nodup _ _)

def r228QLayer (b n : TreeN) : FinPot (r228Q b) :=
  omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _))
    (fun _ => r228QAmplitude b n) (r228QLayerWords b n)

def r228QConstPot (b : TreeN) : FinPot (r228Q b) :=
  omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _))
    (omegaHaarConstantCode (r228Q b) (r228QConstant b))

def r228QTrunc (b : TreeN) : TreeN → FinPot (r228Q b)
  | [] => r228QConstPot b
  | _ :: n => (r228QTrunc b n).add (r228QLayer b n)

theorem r228_q_layer_values (b n : TreeN) (w : Word (Child (r228Q b))) :
    (r228QLayer b n).fn w = sumL (r228QLayerWords b n)
      (fun u => omegaHaarBlockValue u (r228QAmplitude b n) w) :=
  omegaHaarBlockPotSum_values (natCast_pos (TreeN.zero_lt_succ _)) _ _
    (fun _ _ => r228_q_amplitude_balanced b n) w

theorem r228_q_layer_balanced (b n : TreeN) : OmegaHaarFiniteBalanced (r228QLayer b n) := by
  let hq : (𝟘 : QStar) < natCast (r228Q b) := natCast_pos (TreeN.zero_lt_succ _)
  let A := fun _ : Word (Child (r228Q b)) => r228QAmplitude b n
  have h (L : List (Word (Child (r228Q b)))) : OmegaHaarFiniteBalanced (omegaHaarBlockPotSum hq A L) := by
    induction L with
    | nil => exact omegaHaarFiniteBalanced_zero _
    | cons u L ih =>
      change OmegaHaarFiniteBalanced ((omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))).add
        (omegaHaarBlockPotSum hq A L))
      exact omegaHaarFiniteBalanced_add _ _ (omegaHaarWordPot_balanced _) ih
  exact h _

theorem r228_q_trunc_balanced (b n : TreeN) : OmegaHaarFiniteBalanced (r228QTrunc b n) := by
  induction n with
  | nil => exact omegaHaarWordPot_balanced _
  | cons c n ih =>
    cases c
    exact omegaHaarFiniteBalanced_add _ _ ih (r228_q_layer_balanced b n)

theorem r228_q_trunc_balance_fixed (b n : TreeN) :
    FinPot.Eqv (omegaHaarBalancePot (r228QTrunc b n)) (r228QTrunc b n) :=
  omegaHaarBalancePot_fixed _ (r228_q_trunc_balanced b n)

def R228QFormTail (b : TreeN) : Prop :=
  ∀ i j : TreeN, TreeN.PathLE i j →
    (omegaHaarStageForm (TreeN.succ b)).sq ((r228QTrunc b j).sub (r228QTrunc b i)) ≤ eps (K := QStar) i

theorem r228_q_cauchy (b : TreeN) (ht : R228QFormTail b)
    (k i j : TreeN) (hi : TreeN.PathLE (k+k) i) (hj : TreeN.PathLE (k+k) j) :
    (omegaHaarStageForm (TreeN.succ b)).sq ((r228QTrunc b i).sub (r228QTrunc b j)) ≤
      eps (K := QStar) k * eps k := by
  rw [← eps_add (K := QStar) k k]
  cases TreeN.le_or_lt i j with
  | inl hij =>
    rw [(omegaHaarStageForm (TreeN.succ b)).sq_sub_comm]
    exact TOField.le_trans (ht i j hij) (eps_le_eps hi)
  | inr hji => exact TOField.le_trans (ht j i (TreeN.le_of_lt hji)) (eps_le_eps hj)

def r228QMC (b : TreeN) (ht : R228QFormTail b) : MC (omegaHaarStageForm (TreeN.succ b)) where
  seq := r228QTrunc b
  mod := fun k => k+k
  cauchy := r228_q_cauchy b ht

def r228QStage (root : OmegaNode TreeN.zero) (b : TreeN) (ht : R228QFormTail b) : OmegaHaarBalancedStage (TreeN.succ b) :=
  (omegaHaarNamedStage_ofBalancedMC ⟨root, TreeN.succ b⟩
    (r228QMC b ht) (r228_q_trunc_balanced b)).stage

end LocalStar.Rootless
