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

theorem r237_nested_reverse_commute (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE d a) (X : R174Vector p) :
    omegaHaarCompletion_commutator p a d X = omegaHaarCompletion_zero p := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mpr
  exact ((omegaHaarCompletion_difference_zero_iff p _ _).mp
    (omegaHaarCompletion_commutator_nested_zero p d a h X)).symm

theorem r237_cross_pair_noncommute (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U V : R174Vector p)
    (hU : omegaHaarCompletion_reminimize p a U = U)
    (hV : omegaHaarCompletion_reminimize p d V = V)
    (horth : ∀ X : R174Vector p, omegaHaarCompletion_reminimize p a X = X →
      omegaHaarCompletion_reminimize p d X = X → omegaHaarCompletion_pair p U X = 𝟘)
    (hne : omegaHaarCompletion_pair p U V ≠ 𝟘) :
    omegaHaarCompletion_commutator p a d V ≠ omegaHaarCompletion_zero p := by
  intro h
  have hc := (omegaHaarCompletion_difference_zero_iff p _ _).mp h
  change omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d V) =
    omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a V) at hc
  rw [hV] at hc
  have hz := horth (omegaHaarCompletion_reminimize p a V) (omegaHaarCompletion_reminimize_idem p a V) hc.symm
  rw [← omegaHaarCompletion_reminimize_selfAdjoint p a U V,hU] at hz
  exact hne hz

theorem r237_cross_pair_no_two_step_return (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U V : R174Vector p)
    (hU : omegaHaarCompletion_reminimize p a U = U)
    (hV : omegaHaarCompletion_reminimize p d V = V)
    (horth : ∀ X : R174Vector p, omegaHaarCompletion_reminimize p a X = X →
      omegaHaarCompletion_reminimize p d X = X → omegaHaarCompletion_pair p U X = 𝟘)
    (hne : omegaHaarCompletion_pair p U V ≠ 𝟘) :
    omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseStep p a d V) ≠ V := by
  intro h
  exact r237_cross_pair_noncommute p a d U V hU hV horth hne
    ((omegaHaarCompletion_responseStep_square_fixed_iff p a d V).mp h)

theorem r237_word_suffix_selected {q : TreeN} (s t : Word TreeN) (u : Word (Child q))
    (h : appL s t = ArityEmbedding.wordOmega u) :
    ∃ v : Word (Child q), ArityEmbedding.wordOmega v = t := by
  induction s generalizing u with
  | nil => exact ⟨u,h.symm⟩
  | cons c s ih =>
    cases u with
    | nil => cases h
    | cons d u =>
      have h' : c :: appL s t = d.idx :: ArityEmbedding.wordOmega u := h
      exact ih u (List.cons.inj h').2

theorem r237_selected_ancestor (a d v : OmegaNode TreeN.zero) (q : TreeN)
    (had : OmegaInCone TreeN.zero a d) (hdv : OmegaInCone TreeN.zero d v)
    (hav : OmegaSelectedWordReach TreeN.zero a q v) :
    OmegaSelectedWordReach TreeN.zero a q d := by
  obtain ⟨t,ht⟩ := had
  obtain ⟨s,hs⟩ := hdv
  obtain ⟨u,hu⟩ := (omegaSelectedWordReach_iff_image TreeN.zero a q v).mp hav
  have he : appL s t = ArityEmbedding.wordOmega u := by
    apply omegaDescend_word_injective TreeN.zero a
    rw [omegaDescend_appL_words,ht]
    exact hs.trans hu.symm
  obtain ⟨w,hw⟩ := r237_word_suffix_selected s t u he
  apply (omegaSelectedWordReach_iff_image TreeN.zero a q d).mpr
  exact ⟨w,(congrArg (omegaDescend TreeN.zero a) hw).trans ht⟩

theorem r237_overlapping_roots (a d : OmegaHaarAnchorIndex) (v : OmegaNode TreeN.zero)
    (ha : OmegaSelectedWordReach TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) v)
    (hd : OmegaSelectedWordReach TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) v) :
    OmegaSelectedWordReach TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) d.root ∨
    OmegaSelectedWordReach TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) a.root := by
  obtain ⟨w,hw⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp ha
  obtain ⟨u,hu⟩ := (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mp hd
  have h1 : OmegaInCone TreeN.zero a.root v := ⟨ArityEmbedding.wordOmega w,hw⟩
  have h2 : OmegaInCone TreeN.zero d.root v := ⟨ArityEmbedding.wordOmega u,hu⟩
  cases r191Cone_common_ancestor_comparable a.root d.root v h1 h2 with
  | inl h => exact Or.inl (r237_selected_ancestor a.root d.root v _ h h2 ha)
  | inr h => exact Or.inr (r237_selected_ancestor d.root a.root v _ h h1 hd)

theorem r237_edge_overlap_crossed (a d : OmegaHaarAnchorIndex) (e : OmegaOrientedEdge TreeN.zero)
    (m n : TreeN)
    (ha : InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) m))
    (hd : InL e (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n))
    (hna : ¬ OmegaHaarAnchorLE a d) (hnd : ¬ OmegaHaarAnchorLE d a) :
    (OmegaSelectedWordReach TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) d.root ∧ TreeN.PathLT a.b d.b) ∨
    (OmegaSelectedWordReach TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) a.root ∧ TreeN.PathLT d.b a.b) := by
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero _ _ _ e ha
  obtain ⟨u,f,_,hu⟩ := omegaSectorEdgeCut_member TreeN.zero _ _ _ e hd
  have h1 : OmegaSelectedWordReach TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) e.1 :=
    (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mpr ⟨w,(congrArg Prod.fst hw).symm⟩
  have h2 : OmegaSelectedWordReach TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) e.1 :=
    (omegaSelectedWordReach_iff_image TreeN.zero _ _ _).mpr ⟨u,(congrArg Prod.fst hu).symm⟩
  cases r237_overlapping_roots a d e.1 h1 h2 with
  | inl h =>
    cases TreeN.le_or_lt d.b a.b with
    | inl hl => exact (hnd ⟨hl,h⟩).elim
    | inr hl => exact Or.inl ⟨h,hl⟩
  | inr h =>
    cases TreeN.le_or_lt a.b d.b with
    | inl hl => exact (hna ⟨hl,h⟩).elim
    | inr hl => exact Or.inr ⟨h,hl⟩

end LocalStar.Rootless
