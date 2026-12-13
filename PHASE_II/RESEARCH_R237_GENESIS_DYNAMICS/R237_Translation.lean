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
open Energy FTree Ground PolyId

theorem r237_height_translate (t : TreeZ) (v : OmegaNode TreeN.zero) :
    omegaHeight TreeN.zero (omegaTranslate TreeN.zero t v) = omegaHeight TreeN.zero v + t := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
    change (z+t)+TreeZ.ofN (TreeN.succ (Word.depth w)) = (z+TreeZ.ofN (TreeN.succ (Word.depth w)))+t
    rw [TreeZ.add_assoc',TreeZ.add_comm' t (TreeZ.ofN (TreeN.succ (Word.depth w))),← TreeZ.add_assoc']

theorem r237_translate_selected (t : TreeZ) (v : OmegaNode TreeN.zero) (b : TreeN) (w : Word (Child b)) :
    omegaTranslate TreeN.zero t (omegaSelectedWordNode TreeN.zero v w) =
      omegaSelectedWordNode TreeN.zero (omegaTranslate TreeN.zero t v) w :=
  omegaTranslate_descend TreeN.zero t v (ArityEmbedding.wordOmega w)

theorem r237_translate_reach_iff (t : TreeZ) (v u : OmegaNode TreeN.zero) (b : TreeN) :
    OmegaSelectedWordReach TreeN.zero (omegaTranslate TreeN.zero t v) b (omegaTranslate TreeN.zero t u) ↔
      OmegaSelectedWordReach TreeN.zero v b u := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ b _).mp h
    exact (omegaSelectedWordReach_iff_image TreeN.zero v b u).mpr
      ⟨w,omegaTranslate_injective TreeN.zero t ((r237_translate_selected t v b w).trans hw)⟩
  · intro h
    obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero v b u).mp h
    exact (omegaSelectedWordReach_iff_image TreeN.zero _ b _).mpr
      ⟨w,(r237_translate_selected t v b w).symm.trans (congrArg (omegaTranslate TreeN.zero t) hw)⟩

def r237TranslateAnchor (t : TreeZ) (a : OmegaHaarAnchorIndex) : OmegaHaarAnchorIndex :=
  ⟨omegaTranslate TreeN.zero t a.root,a.b⟩

theorem r237_translate_anchor_order (t : TreeZ) (a d : OmegaHaarAnchorIndex) :
    OmegaHaarAnchorLE (r237TranslateAnchor t a) (r237TranslateAnchor t d) ↔ OmegaHaarAnchorLE a d := by
  constructor
  · intro h
    exact ⟨h.1,(r237_translate_reach_iff t d.root a.root (TreeN.succ (TreeN.succ d.b))).mp h.2⟩
  · intro h
    exact ⟨h.1,(r237_translate_reach_iff t d.root a.root (TreeN.succ (TreeN.succ d.b))).mpr h.2⟩

theorem r237_translate_cone (t : TreeZ) (v u : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero (omegaTranslate TreeN.zero t v) (omegaTranslate TreeN.zero t u) ↔ OmegaInCone TreeN.zero v u := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := h
    exact ⟨w,omegaTranslate_injective TreeN.zero t ((omegaTranslate_descend TreeN.zero t v w).trans hw)⟩
  · intro h
    obtain ⟨w,hw⟩ := h
    exact ⟨w,(omegaTranslate_descend TreeN.zero t v w).symm.trans (congrArg (omegaTranslate TreeN.zero t) hw)⟩

theorem r237_translate_shifted_mode (t : TreeZ) (b : TreeN) (v u : OmegaNode TreeN.zero) (A : TreeN → QStar) :
    omegaShiftedHaarMode b (omegaTranslate TreeN.zero t v) A (omegaTranslate TreeN.zero t u) = omegaShiftedHaarMode b v A u := by
  letI : Decidable (OmegaInCone TreeN.zero v u) := omegaConeDecidable v u
  by_cases h : OmegaInCone TreeN.zero v u
  · obtain ⟨w,hw⟩ := h
    rw [← hw,omegaTranslate_descend,omegaShiftedHaarMode_descend,omegaShiftedHaarMode_descend]
  · exact (omegaShiftedHaarMode_exterior b _ A _ (fun h' => h ((r237_translate_cone t v u).mp h'))).trans
      (omegaShiftedHaarMode_exterior b v A u h).symm

def r237TranslateEdge (t : TreeZ) (e : OmegaOrientedEdge TreeN.zero) : OmegaOrientedEdge TreeN.zero :=
  (omegaTranslate TreeN.zero t e.1,e.2)

theorem r237_translate_edge_injective (t : TreeZ) : Function.Injective (r237TranslateEdge t) := by
  intro e f h
  have h1 : omegaTranslate TreeN.zero t e.1 = omegaTranslate TreeN.zero t f.1 := congrArg Prod.fst h
  have h2 : e.2 = f.2 := (congrArg Prod.snd h :)
  exact Prod.ext (omegaTranslate_injective TreeN.zero t h1) h2

theorem r237_translate_cut_member (t : TreeZ) (v : OmegaNode TreeN.zero) (b n : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    InL (r237TranslateEdge t e) (omegaSectorEdgeCut TreeN.zero (omegaTranslate TreeN.zero t v) b n) ↔
      InL e (omegaSectorEdgeCut TreeN.zero v b n) := by
  have heq (w : Word (Child b)) (c : Child b) :
      r237TranslateEdge t (omegaSelectedPrimitiveEdge TreeN.zero v w c) =
        omegaSelectedPrimitiveEdge TreeN.zero (omegaTranslate TreeN.zero t v) w c :=
    Prod.ext (r237_translate_selected t v b w) rfl
  constructor
  · intro h
    obtain ⟨w,c,hlt,he⟩ := omegaSectorEdgeCut_member TreeN.zero _ b n _ h
    have hh := r237_translate_edge_injective t (he.trans (heq w c).symm)
    rw [hh]
    exact omegaSectorEdgeCut_contains TreeN.zero v b n w c hlt
  · intro h
    obtain ⟨w,c,hlt,he⟩ := omegaSectorEdgeCut_member TreeN.zero v b n e h
    rw [he,heq]
    exact omegaSectorEdgeCut_contains TreeN.zero _ b n w c hlt

theorem r237_translate_finiteLift (t : TreeZ) (b : TreeN) (v u : OmegaNode TreeN.zero)
    (p : FinPot (TreeN.succ (TreeN.succ b))) :
    omegaHaarFiniteLift b (omegaTranslate TreeN.zero t v) p (omegaTranslate TreeN.zero t u) =
      omegaHaarFiniteLift b v p u := by
  unfold omegaHaarFiniteLift omegaAddConstant omegaHaarCoefficientPotential
  apply congrArg (fun a : QStar => a + p.fn [])
  apply sumL_congr
  intro w _
  rw [← r237_translate_selected t v _ w]
  exact r237_translate_shifted_mode t (TreeN.succ b) _ u _

theorem r237_translate_realLift (t : TreeZ) (b : TreeN) (v u : OmegaNode TreeN.zero)
    (hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)))
    (hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (X : Comp (omegaHaarFormNorm _ hq hp)) :
    omegaHaarRealLift b (omegaTranslate TreeN.zero t v) hq hp z label hl X (omegaTranslate TreeN.zero t u) =
      omegaHaarRealLift b v hq hp z label hl X u := by
  induction X using Quotient.ind with
  | _ X =>
    let Y := omegaHaarFormBalanceMC hq hp X
    have hY : ∀ n, OmegaHaarFiniteBalanced (Y.seq n) := fun n => omegaHaarBalancePot_balanced hq (X.seq n)
    change omegaHaarRealLiftMC b (omegaTranslate TreeN.zero t v) hq hp Y hY z label hl (omegaTranslate TreeN.zero t u) =
      omegaHaarRealLiftMC b v hq hp Y hY z label hl u
    have h1 := omegaHaarRealLiftMC_pointwise b (omegaTranslate TreeN.zero t v) hq hp Y hY z label hl (omegaTranslate TreeN.zero t u)
    have he : (fun n => TreeR.ofQ (omegaHaarFiniteLift b (omegaTranslate TreeN.zero t v) (Y.seq n) (omegaTranslate TreeN.zero t u))) =
        fun n => TreeR.ofQ (omegaHaarFiniteLift b v (Y.seq n) u) := by
      funext n
      exact congrArg TreeR.ofQ (r237_translate_finiteLift t b v u (Y.seq n))
    rw [he] at h1
    exact TreeR.limit_unique h1 (omegaHaarRealLiftMC_pointwise b v hq hp Y hY z label hl u)

end LocalStar.Rootless
