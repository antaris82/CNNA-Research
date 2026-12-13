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

def r228Finite (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f) :
    OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_includeNamed p (omegaHaarFiniteNamedStage a f hf)

theorem r228_includeNamed_eq_union (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) :
    omegaHaarCompletion_includeNamed p a =
      omegaHaarCompletion_includeUnion p (omegaHaarNamedStage_union a) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_includeNamed_pinned, omegaHaarCompletion_includeUnion_pinned] <;> rfl

theorem r228_finite_fixed (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f) :
    omegaHaarCompletion_reminimize p a (r228Finite p a f hf) = r228Finite p a f hf := by
  unfold r228Finite
  rw [r228_includeNamed_eq_union]
  exact omegaHaarCompletion_reminimize_fixesStage p a _

theorem r228_finite_potential (a : OmegaHaarAnchorIndex)
    (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f) :
    omegaHaarStagePotential a.root a.b (omegaHaarFiniteNamedStage a f hf).stage =
      fun v => TreeR.ofQ (omegaHaarFiniteLift a.b a.root f v) := by
  change omegaHaarRealLift a.b a.root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos a.b)) TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) (Energy.embed (omegaHaarStageForm a.b) f) = _
  exact omegaHaarRealLift_finite a.b a.root _ _ _ _ _ f hf

theorem r228_named_finite_approx (p : OmegaNode TreeN.zero) (a : OmegaHaarNamedStage) (k : TreeN) :
    ∃ (f : FinPot (TreeN.succ (TreeN.succ a.index.b))) (hf : OmegaHaarFiniteBalanced f),
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p
        (omegaHaarCompletion_includeNamed p a) (r228Finite p a.index f hf)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  let b := a.index.b
  let root := a.index.root
  let hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) := natCast_pos (TreeN.zero_lt_succ _)
  let hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ b)) + -𝟙 := le_of_lt (omegaHaarBranching_sub_one_pos b)
  let X := omegaHaarFormBalanceMC hq hp a.form
  let hX : ∀ n, OmegaHaarFiniteBalanced (X.seq n) := fun n => omegaHaarBalancePot_balanced hq (a.form.seq n)
  let n := X.mod k
  let f := X.seq n
  let hf := hX n
  refine ⟨f, hf, ?_⟩
  have hpot : omegaHaarStagePotential root b a.stage =
      omegaHaarRealLiftMC b root hq hp X hX TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) := by
    unfold omegaHaarStagePotential
    rw [← a.represents] <;> rfl
  apply (omegaHaarCompletion_energy_exact p _).2
  intro z hz
  obtain ⟨F,hF,rfl⟩ := hz
  rw [omegaHaarCompletion_difference_pinned, omegaHaarCompletion_includeNamed_pinned]
  unfold r228Finite
  rw [omegaHaarCompletion_includeNamed_pinned]
  have he : omegaRealEnergyOn (fun v => (omegaHaarNamedStage_pinned p a).potential v +
      -(omegaHaarNamedStage_pinned p (omegaHaarFiniteNamedStage a.index f hf)).potential v) F =
      omegaRealEnergyOn (fun v => omegaHaarStagePotential root b a.stage v +
        -TreeR.ofQ (omegaHaarFiniteLift b root f v)) F := by
    unfold omegaRealEnergyOn
    apply SComplex.sumRL_congr F
    intro e _
    unfold omegaRealEdgeCost
    rw [omegaRealEdgeDrop_sub, omegaRealEdgeDrop_sub]
    unfold omegaHaarNamedStage_pinned
    rw [omegaHaarGlobalUnion_pinned_edge, omegaHaarGlobalUnion_pinned_edge]
    change (omegaRealEdgeDrop (omegaHaarStagePotential root b a.stage) e +
      -omegaRealEdgeDrop (omegaHaarStagePotential root b (omegaHaarFiniteNamedStage a.index f hf).stage) e) *
      (omegaRealEdgeDrop (omegaHaarStagePotential root b a.stage) e +
      -omegaRealEdgeDrop (omegaHaarStagePotential root b (omegaHaarFiniteNamedStage a.index f hf).stage) e) = _
    rw [r228_finite_potential a.index f hf]
  rw [he, hpot]
  exact omegaHaarRealLiftMC_strong b root hq hp X hX TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) k n (TreeN.le_refl _) F hF

theorem r228_sector_finite_approx (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) (k : TreeN) :
    ∃ (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f),
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p
        (omegaHaarCompletion_reminimize p a U) (r228Finite p a f hf)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  induction U using Quotient.ind with
  | _ Y =>
    let x := omegaHaarNamedReminimize p a Y
    have he : omegaHaarCompletion_reminimize p a (omegaHaarNamedEnergy_class p Y) =
        omegaHaarCompletion_includeNamed p x := by
      rw [r228_includeNamed_eq_union] <;> rfl
    change ∃ (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f),
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p
        (omegaHaarCompletion_reminimize p a (omegaHaarNamedEnergy_class p Y)) (r228Finite p a f hf)) ≤
          TreeR.ofQ (eps (K := QStar) k)
    rw [he]
    exact r228_named_finite_approx p x k

theorem r228_fixed_finite_approx (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) (hU : omegaHaarCompletion_reminimize p a U = U) (k : TreeN) :
    ∃ (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f),
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U (r228Finite p a f hf)) ≤
        TreeR.ofQ (eps (K := QStar) k) := by
  have h := r228_sector_finite_approx p a U k
  rw [hU] at h
  exact h

theorem r228_fixed_orthogonal_finite_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) (hU : omegaHaarCompletion_reminimize p a U = U)
    (h : ∀ (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f),
      omegaHaarCompletion_pair p U (r228Finite p a f hf) = 𝟘) : U = omegaHaarCompletion_zero p := by
  apply (omegaHaarCompletion_pair_definite p U).mp
  apply TreeR.le_antisymm _ (omegaHaarCompletion_pair_nonneg p U)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨f,hf,he⟩ := r228_fixed_finite_approx p a U hU k
  let V := r228Finite p a f hf
  have hv : omegaHaarCompletion_pair p U V = 𝟘 := h f hf
  have hv' : omegaHaarCompletion_pair p V U = 𝟘 := (omegaHaarCompletion_pair_comm p V U).trans hv
  have hd : omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U V) =
      omegaHaarCompletion_pair p U U + omegaHaarCompletion_pair p V V := by
    rw [← omegaHaarCompletion_pair_self]
    simp only [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
      hv, hv', neg_zero, add_zero, zero_add, neg_neg]
  rw [zero_add]
  change omegaHaarCompletion_energy p (omegaHaarCompletion_difference p U V) ≤ _ at he
  rw [hd] at he
  have hle := TreeR.add_le_add_left (omegaHaarCompletion_pair p U U) (omegaHaarCompletion_pair_nonneg p V)
  rw [add_zero] at hle
  exact TreeR.le_trans hle he

def r228AnglePoly (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  let A := omegaHaarAngle p a d
  omegaHaarCompletion_add p (A (A (A U)))
    (omegaHaarCompletion_add p (omegaHaarCompletion_scale p (-(𝟙+l)) (A (A U)))
      (omegaHaarCompletion_scale p l (A U)))

theorem r228_anglePoly_fixed (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (r228AnglePoly p a d l U) = r228AnglePoly p a d l U := by
  unfold r228AnglePoly
  dsimp only
  simp only [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
    omegaHaarAngle_fixed_range]

theorem r228_anglePoly_selfAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r228AnglePoly p a d l U) V =
      omegaHaarCompletion_pair p U (r228AnglePoly p a d l V) := by
  unfold r228AnglePoly
  dsimp only
  simp only [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarAngle_selfAdjoint]

theorem r228_anglePoly_of_finite (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (h : ∀ (f : FinPot (TreeN.succ (TreeN.succ a.b))) (hf : OmegaHaarFiniteBalanced f),
      r228AnglePoly p a d l (r228Finite p a f hf) = omegaHaarCompletion_zero p)
    (U : OmegaHaarNamedEnergyCompletion p) : r228AnglePoly p a d l U = omegaHaarCompletion_zero p := by
  apply r228_fixed_orthogonal_finite_zero p a _ (r228_anglePoly_fixed p a d l U)
  intro f hf
  rw [r228_anglePoly_selfAdjoint, h f hf, omegaHaarCompletion_pair_zero_right]

theorem r228_blockLift (b : TreeN) (root : OmegaNode TreeN.zero) (u : Word (Child (TreeN.succ (TreeN.succ b))))
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A c.idx) = 𝟘) :
    omegaHaarFiniteLift b root
        (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u A)) =
      fun v => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u)
        (omegaFiniteSectorAmplitudeExtend b (fun c => A c.idx)) v := by
  funext v
  let hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) := natCast_pos (TreeN.zero_lt_succ _)
  let p := omegaCylinderCodePot hq (omegaHaarBlockCode u A)
  have hval := omegaHaarBlockCodePot_values hq u A hA
  have hamp : ∀ u', omegaHaarCodeAmplitude b p u' =
      if u' = u then omegaFiniteSectorAmplitudeExtend b (fun c => A c.idx) else fun _ => 𝟘 := by
    intro u'
    unfold omegaHaarCodeAmplitude
    by_cases hu : u' = u
    · rw [ite_eq_left hu]
      apply congrArg (omegaFiniteSectorAmplitudeExtend b)
      funext c
      rw [hval (c::u')]
      unfold omegaHaarBlockValue
      exact ite_eq_left hu
    · rw [ite_eq_right hu]
      funext k
      unfold omegaFiniteSectorAmplitudeExtend
      split
      · exact (hval _).trans (ite_eq_right hu)
      · rfl
  let N := TreeN.maxN p.dep (Word.depth u)
  change omegaHaarCoefficientPotential b root p v + p.fn [] = _
  rw [show p.fn [] = 𝟘 from hval [], add_zero,
    omegaHaarCoefficientPotential_on b root v p N (TreeN.le_maxN_left _ _)]
  let f := fun _ : Word (Child (TreeN.succ (TreeN.succ b))) =>
    omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root u)
      (omegaFiniteSectorAmplitudeExtend b (fun c => A c.idx)) v
  have he : sumL (Tfull (TreeN.succ (TreeN.succ b)) N).verts (fun u' => omegaShiftedHaarMode (TreeN.succ b)
      (omegaSelectedWordNode TreeN.zero root u') (omegaHaarCodeAmplitude b p u') v) =
      sumL (Tfull (TreeN.succ (TreeN.succ b)) N).verts (fun u' => pt u u' * f u') := by
    apply sumL_congr
    intro u' _
    rw [hamp u']
    by_cases hu : u' = u
    · subst u'
      rw [ite_eq_left rfl, pt_self, one_mul]
    · rw [ite_eq_right hu, omegaShiftedHaarMode_zeroAmplitude, pt_ne hu, zero_mul]
  rw [he]
  exact sumL_pt_mem (Tfull (TreeN.succ (TreeN.succ b)) N).nodup ((Tfull_mem N u).mpr (TreeN.le_maxN_right _ _)) f

end LocalStar.Rootless
