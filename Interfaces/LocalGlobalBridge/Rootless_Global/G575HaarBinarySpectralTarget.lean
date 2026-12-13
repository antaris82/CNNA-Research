import Rootless_Global.G573HaarAngleSpectralDefect

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarBinarySpectralVector (o : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (omegaHaarTernaryCommutatorWitness o)

theorem omegaHaarBinarySpectralVector_fixed (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (omegaHaarBinarySpectralVector o) =
      omegaHaarBinarySpectralVector o := omegaHaarCompletion_reminimize_idem o _ _

theorem omegaHaarBinarySpectralVector_nonzero (o : OmegaNode TreeN.zero) :
    omegaHaarBinarySpectralVector o ≠ omegaHaarCompletion_zero o := by
  intro h
  have he := omegaHaarTernaryCommutatorWitness_binaryDrop o
  change omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarBinarySpectralVector o)).potential (o,TreeN.zero) ≠ 𝟘 at he
  apply he
  rw [h,omegaHaarCompletion_zero_pinned]
  change (𝟘 : TreeR QStar) + -𝟘 = 𝟘
  rw [neg_zero,add_zero]

def omegaHaarBinarySpectralLambda : TreeR QStar :=
  TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.one)))

theorem omegaHaarAngleMode_of_selectedTrace (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_reminimize p a U = U) (x : OmegaHaarBalancedStage a.b)
    (ht : OmegaHaarStageTrace a.root a.b
      (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p d U)) a.root).potential x)
    (hx : omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a x) = omegaHaarCompletion_scale p l U) :
    OmegaHaarAngleMode p a d l U := by
  refine ⟨h,?_⟩
  unfold omegaHaarAngle
  rw [h]
  have he := omegaHaarStageTrace_unique a _ _ _
    (omegaHaarCompletion_sectorStage_trace p a (omegaHaarCompletion_reminimize p d U)) ht
  change omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a (omegaHaarCompletion_sectorStage p a (omegaHaarCompletion_reminimize p d U))) = _
  rw [he]
  exact hx

end Rootless
end LocalStar
