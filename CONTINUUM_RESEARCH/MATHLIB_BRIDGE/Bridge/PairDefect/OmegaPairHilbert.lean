import Bridge.PairDefect.OmegaRealCarrier
import Phase3_0059.AmbientShiftLaws
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend
-- CL-86 (claim 9a234129bfb14c6cb05479a8611f76e4): accepted candidate OmegaPairHilbert.lean, body verbatim; integrated as comparison module Bridge.PairDefect.OmegaPairHilbert.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped InnerProductSpace

namespace CNNAComparison.OmegaPair

open LocalStar LocalStar.Rootless

noncomputable section

variable (o : OmegaNode TreeN.zero)

variable (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)

abbrev shiftNative (a : R174Vector o) := p3bhLift o b x ρ (p3bhPairShift o b x ρ) a
abbrev backNative (a : R174Vector o) := p3bhLift o b x ρ (p3bhPairBack o b x ρ) a

def shiftCore : RealCore o →ₗᵢ[ℝ] RealCore o where
  toFun := shiftNative o b x ρ
  map_add' a d := by
    apply omegaHaarCompletion_pair_ext o
    intro c
    change omegaHaarCompletion_pair o c (shiftNative o b x ρ (omegaHaarCompletion_add o a d)) =
      omegaHaarCompletion_pair o c (omegaHaarCompletion_add o (shiftNative o b x ρ a) (shiftNative o b x ρ d))
    rw [omegaHaarCompletion_pair_comm o c,omegaHaarCompletion_pair_comm o c,
      p3bi_ambient_adjoint,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,
      p3bi_ambient_adjoint,p3bi_ambient_adjoint]
  map_smul' r a := by
    apply omegaHaarCompletion_pair_ext o
    intro c
    change omegaHaarCompletion_pair o c (shiftNative o b x ρ (omegaHaarCompletion_scale o (realInput r) a)) =
      omegaHaarCompletion_pair o c (omegaHaarCompletion_scale o (realInput r) (shiftNative o b x ρ a))
    rw [omegaHaarCompletion_pair_comm o c,omegaHaarCompletion_pair_comm o c,
      p3bi_ambient_adjoint,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,p3bi_ambient_adjoint]
  norm_map' a := by
    change Real.sqrt (realValue (omegaHaarCompletion_pair o (shiftNative o b x ρ a) (shiftNative o b x ρ a))) =
      Real.sqrt (realValue (omegaHaarCompletion_pair o a a))
    rw [p3bh_ambient_shift_pair]

def shift : RealHilbert o →L[ℝ] RealHilbert o :=
  (shiftCore o b x ρ).completion.toContinuousLinearMap

def back : RealHilbert o →L[ℝ] RealHilbert o :=
  (shift o b x ρ).adjoint

theorem shift_embed (a : R174Vector o) :
    shift o b x ρ (embed o a) = embed o (shiftNative o b x ρ a) :=
  (shiftCore o b x ρ).completion_apply_coe a

theorem shift_embed_fixed_residual (a : R174Vector o)
    (ha : p3bdProjector o b x ρ a = omegaHaarCompletion_zero o) :
    shift o b x ρ (embed o a) = embed o a := by
  rw [shift_embed]
  exact congrArg (embed o) (p3bh_ambient_shift_fix_complement o b x ρ a ha)

theorem shift_isometry : Isometry (shift o b x ρ) :=
  (shiftCore o b x ρ).completion.isometry

theorem back_embed (a : R174Vector o) :
    back o b x ρ (embed o a) = embed o (backNative o b x ρ a) := by
  apply ext_inner_left ℝ
  intro z
  refine UniformSpace.Completion.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro c
  change ⟪embed o c,back o b x ρ (embed o a)⟫_ℝ = ⟪embed o c,embed o (backNative o b x ρ a)⟫_ℝ
  rw [back,ContinuousLinearMap.adjoint_inner_right,shift_embed,embed_pair,embed_pair,p3bi_ambient_adjoint]

end

end CNNAComparison.OmegaPair
