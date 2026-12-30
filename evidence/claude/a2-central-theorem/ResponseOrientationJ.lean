import ResponseOrientation
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport
import Phase3_0054.GlobalProjectorMap

/-! The local quarter-turn of every admitted path plane keeps its sign as well. -/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

variable {p : OmegaNode TreeN.zero} {l m : OmegaHaarAnchorIndex}

/-- No pairing-preserving map commuting with every complement turns the local `J` into `-J`. -/
theorem local_quarter_turn_no_flip (D : R252RankData p l m) (V : ResponseSymmetry p)
    (iso : ∀ x y, omegaHaarCompletion_pair p (V.T x) (V.T y) = omegaHaarCompletion_pair p x y) :
    ¬ ∀ x, V.T (r252J D x) = omegaHaarCompletion_neg p (r252J D (V.T x)) := by
  intro flip
  have h := response_symmetry_no_flip p V iso (r252J D) (fun s X => r252_J_scale D X s) flip
    (r252Plane D 𝟙 𝟘)
  rw [r252_J_plane] at h
  have hz : r252Plane D 𝟘 𝟘 = omegaHaarCompletion_zero p := by
    unfold r252Plane omegaHaarSpectralPlane
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
  have h2 := r252_plane_injective D (-𝟘) 𝟙 𝟘 𝟘 (h.trans hz.symm)
  exact TreeR.zero_ne_one h2.2.symm

/-- In particular on the plane of every admitted path and every pair of widths `q < r`. -/
theorem path_quarter_turn_no_flip (q r : TreeN) (hq : TreeN.PathLT q r)
    (x : Child (r248Arity q)) (ρ : R248Word q) (V : ResponseSymmetry p)
    (iso : ∀ x y, omegaHaarCompletion_pair p (V.T x) (V.T y) = omegaHaarCompletion_pair p x y) :
    ¬ ∀ X, V.T (r252J (r252PathData p q r hq x ρ) X) =
      omegaHaarCompletion_neg p (r252J (r252PathData p q r hq x ρ) (V.T X)) :=
  local_quarter_turn_no_flip _ V iso

/-- For the `J` of the paired space, extended by zero, a flip would kill the whole paired space. -/
theorem paired_quarter_turn_no_flip (o : OmegaNode TreeN.zero) (b : TreeN)
    (x : Child (r248Arity b)) (ρ : R248Word b) (V : ResponseSymmetry o)
    (iso : ∀ x y, omegaHaarCompletion_pair o (V.T x) (V.T y) = omegaHaarCompletion_pair o x y)
    (flip : ∀ X, V.T (p3bdGlobalJ o b x ρ X) =
      omegaHaarCompletion_neg o (p3bdGlobalJ o b x ρ (V.T X))) (X : OmegaHaarNamedEnergyCompletion o) :
    p3bdProjector o b x ρ X = omegaHaarCompletion_zero o := by
  have hs : ∀ r X, p3bdGlobalJ o b x ρ (omegaHaarCompletion_scale o r X) =
      omegaHaarCompletion_scale o r (p3bdGlobalJ o b x ρ X) := by
    intro r X
    unfold p3bdGlobalJ
    rw [p3bd_component_scale,p3h_pair_J_scale,p3h_pair_realize_scale]
  have hz := response_symmetry_no_flip o V iso _ hs flip
  have h := p3bd_global_J_square o b x ρ X
  rw [hz] at h
  apply omegaHaarCompletion_pair_ext o
  intro y
  have hy := congrArg (omegaHaarCompletion_pair o y) h
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right] at hy
  rw [omegaHaarCompletion_pair_zero_right]
  have := congrArg Neg.neg hy
  rw [neg_neg,neg_zero] at this
  exact this.symm

end LocalStar.Rootless
