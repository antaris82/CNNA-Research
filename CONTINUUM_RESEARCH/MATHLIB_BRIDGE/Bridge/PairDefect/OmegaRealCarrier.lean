import Bridge.RealEvaluation
import Rootless_Global.G557HaarCompletionModuleLaws
import Mathlib.Analysis.InnerProductSpace.Completion
-- CL-86 (claim 9a234129bfb14c6cb05479a8611f76e4): accepted candidate OmegaRealCarrier.lean, body verbatim; integrated as comparison module Bridge.PairDefect.OmegaRealCarrier.
-- No import line was renamed; all other lines are unchanged.

open scoped InnerProductSpace

namespace CNNAComparison.OmegaPair

open LocalStar LocalStar.Rootless

noncomputable section

abbrev RealCore (o : OmegaNode TreeN.zero) := OmegaHaarNamedEnergyCompletion o

variable (o : OmegaNode TreeN.zero)

scoped instance instCoreZero : Zero (RealCore o) := ⟨omegaHaarCompletion_zero o⟩
scoped instance instCoreAdd : Add (RealCore o) := ⟨omegaHaarCompletion_add o⟩
scoped instance instCoreNeg : Neg (RealCore o) := ⟨omegaHaarCompletion_neg o⟩

scoped instance instCoreAddCommGroup : AddCommGroup (RealCore o) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := omegaHaarCompletion_add_assoc o
  add_comm := omegaHaarCompletion_add_comm o
  zero_add := omegaHaarCompletion_zero_add o
  add_zero := omegaHaarCompletion_add_zero o
  neg_add_cancel a := (omegaHaarCompletion_add_comm o _ _).trans (omegaHaarCompletion_add_neg_cancel o a)

scoped instance instCoreRealSMul : SMul ℝ (RealCore o) := ⟨fun r a => omegaHaarCompletion_scale o (realInput r) a⟩

private theorem input_one : realInput 1 = (CSR.one : TreeRStar) :=
  real_injective ((realInput_spec 1).trans real_one.symm)

private theorem input_zero : realInput 0 = (CSR.zero : TreeRStar) :=
  real_injective ((realInput_spec 0).trans real_zero.symm)

private theorem input_add (r s : ℝ) : realInput (r+s) = realInput r + realInput s := by
  apply real_injective
  rw [real_add,realInput_spec,realInput_spec,realInput_spec]

private theorem input_mul (r s : ℝ) : realInput (r*s) = realInput r * realInput s := by
  apply real_injective
  rw [real_mul,realInput_spec,realInput_spec,realInput_spec]

scoped instance instCoreRealModule : Module ℝ (RealCore o) where
  one_smul a := by
    change omegaHaarCompletion_scale o (realInput 1) a = a
    rw [input_one,omegaHaarCompletion_scale_one]
  zero_smul a := by
    change omegaHaarCompletion_scale o (realInput 0) a = omegaHaarCompletion_zero o
    rw [input_zero,omegaHaarCompletion_scale_zero]
  smul_zero r := omegaHaarCompletion_scale_zeroVector o (realInput r)
  add_smul r s a := by
    change omegaHaarCompletion_scale o (realInput (r+s)) a = _
    rw [input_add,omegaHaarCompletion_scale_add_scalar]
    rfl
  mul_smul r s a := by
    change omegaHaarCompletion_scale o (realInput (r*s)) a = _
    rw [input_mul]
    exact (omegaHaarCompletion_scale_mul o a _ _).symm
  smul_add r a b := omegaHaarCompletion_scale_add o a b (realInput r)

@[instance_reducible]
def realPairCore : InnerProductSpace.Core ℝ (RealCore o) where
  inner a b := realValue (omegaHaarCompletion_pair o a b)
  conj_inner_symm a b := congrArg realValue (omegaHaarCompletion_pair_comm o b a)
  re_inner_nonneg a := by
    have h := (real_le _ _).mp (omegaHaarCompletion_pair_nonneg o a)
    rwa [real_zero] at h
  add_left a b c := by
    change realValue (omegaHaarCompletion_pair o (omegaHaarCompletion_add o a b) c) = _
    rw [omegaHaarCompletion_pair_add_left,real_add]
  smul_left a b r := by
    change realValue (omegaHaarCompletion_pair o (omegaHaarCompletion_scale o (realInput r) a) b) = _
    rw [omegaHaarCompletion_pair_scale_left,real_mul,realInput_spec]
    rfl
  definite a h := (omegaHaarCompletion_pair_definite o a).1 (real_injective (h.trans real_zero.symm))

scoped instance instCoreNorm : NormedAddCommGroup (RealCore o) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (RealCore o) _ _ _ (realPairCore o)

scoped instance instCoreInner : InnerProductSpace ℝ (RealCore o) := InnerProductSpace.ofCore (realPairCore o).toCore

abbrev RealHilbert := UniformSpace.Completion (RealCore o)

def embed : OmegaHaarNamedEnergyCompletion o → RealHilbert o := fun a => ((show RealCore o from a) : RealHilbert o)

theorem embed_injective : Function.Injective (embed o) :=
  UniformSpace.Completion.coe_injective (RealCore o)

theorem embed_dense : DenseRange (embed o) :=
  UniformSpace.Completion.denseRange_coe

theorem embed_pair (a b : OmegaHaarNamedEnergyCompletion o) :
    ⟪embed o a,embed o b⟫_ℝ = realValue (omegaHaarCompletion_pair o a b) :=
  UniformSpace.Completion.inner_coe (𝕜 := ℝ) (show RealCore o from a) (show RealCore o from b)

end

end CNNAComparison.OmegaPair
