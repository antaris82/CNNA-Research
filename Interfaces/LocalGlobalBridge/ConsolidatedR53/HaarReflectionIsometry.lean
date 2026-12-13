import Rootless_Global.G659HaarTwistedLieBridge
import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField TreeR ListOps

namespace LocalStar.Rootless

theorem r53_projector_reflection_pair_isometry
    (p : OmegaNode TreeN.zero) (P : R165Endo p)
    (hs : R165SelfAdjoint p P)
    (hi : ∀ U, P (P U) = P U)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r165ProjectorReflection p P U)
        (r165ProjectorReflection p P V) =
      omegaHaarCompletion_pair p U V := by
  rw [r177Reflection_selfAdjoint p P hs U (r165ProjectorReflection p P V),
      r177Reflection_involution p P hs hi V]

theorem r53_finite_edge_reflection_pair_isometry
    (p : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p
        (r165ProjectorReflection p (r164EdgeProjection p F) U)
        (r165ProjectorReflection p (r164EdgeProjection p F) V) =
      omegaHaarCompletion_pair p U V :=
  r53_projector_reflection_pair_isometry p (r164EdgeProjection p F)
    (r164EdgeProjection_selfAdjoint p F)
    (r164EdgeProjection_idem p F hF) U V

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r53_projector_reflection_pair_isometry
#print axioms LocalStar.Rootless.r53_finite_edge_reflection_pair_isometry
