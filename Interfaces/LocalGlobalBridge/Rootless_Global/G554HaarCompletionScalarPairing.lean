import Rootless_Global.G553HaarCompletionRealScaling

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarRealCross_scale_right (F : List (OmegaOrientedEdge TreeN.zero))
    (U V : OmegaNode TreeN.zero → TreeR QStar) (r : TreeR QStar) :
    omegaRealPrimitiveCross F U (omegaRealScale r V) = r * omegaRealPrimitiveCross F U V := by
  unfold omegaRealPrimitiveCross
  rw [← SComplex.sumRL_mul_left]
  apply SComplex.sumRL_congr F
  intro e _
  rw [omegaRealEdgeDrop_scale,mul_left_comm]

theorem omegaHaarCompletion_pair_scale_right (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    omegaHaarCompletion_pair p A (omegaHaarCompletion_scale p r B) = r * omegaHaarCompletion_pair p A B := by
  have h := omegaHaarCompletion_pair_converges p A (omegaHaarCompletion_scale p r B)
  rw [omegaHaarCompletion_scale_pinned] at h
  let U := (omegaHaarNamedEnergyCompletion_pinned p A).potential
  let V := (omegaHaarNamedEnergyCompletion_pinned p B).potential
  have he : (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U (omegaRealScale r V)) =
      fun n => r * omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V :=
    funext (fun n => omegaHaarRealCross_scale_right (omegaEdgeExhaustion n) U V r)
  change TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U (omegaRealScale r V)) _ at h
  rw [he] at h
  exact TreeR.limit_unique h (TreeR.converges_mul (omegaRealConverges_constant r) (omegaHaarCompletion_pair_converges p A B))

theorem omegaHaarCompletion_pair_scale_left (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_scale p r A) B = r * omegaHaarCompletion_pair p A B := by
  rw [omegaHaarCompletion_pair_comm p (omegaHaarCompletion_scale p r A) B,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p B A]

theorem omegaHaarCompletion_energy_scale (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_scale p r A) = (r*r) * omegaHaarCompletion_energy p A := by
  rw [← omegaHaarCompletion_pair_self p (omegaHaarCompletion_scale p r A),omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,← mul_assoc,omegaHaarCompletion_pair_self]

theorem omegaHaarCompletion_scale_one (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_scale p 𝟙 A = A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_scale_pinned]
  apply omegaPinnedReal_ext
  exact omegaPinnedRealScale_one_potential _

theorem omegaHaarCompletion_scale_mul (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) (r s : TreeR QStar) :
    omegaHaarCompletion_scale p r (omegaHaarCompletion_scale p s A) = omegaHaarCompletion_scale p (r*s) A := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_scale_pinned,omegaHaarCompletion_scale_pinned,omegaHaarCompletion_scale_pinned]
  apply omegaPinnedReal_ext
  exact omegaPinnedRealScale_mul_potential r s _

theorem omegaHaarCompletion_scale_add_scalar (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) (r s : TreeR QStar) :
    omegaHaarCompletion_scale p (r+s) A = omegaHaarCompletion_add p (omegaHaarCompletion_scale p r A) (omegaHaarCompletion_scale p s A) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_scale_pinned,omegaHaarCompletion_add_pinned,omegaHaarCompletion_scale_pinned,omegaHaarCompletion_scale_pinned]
  apply omegaPinnedReal_ext
  exact omegaPinnedRealScale_add_scalar_potential r s _

theorem omegaHaarCompletion_scale_add (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    omegaHaarCompletion_scale p r (omegaHaarCompletion_add p A B) =
      omegaHaarCompletion_add p (omegaHaarCompletion_scale p r A) (omegaHaarCompletion_scale p r B) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_scale_pinned,omegaHaarCompletion_add_pinned,omegaHaarCompletion_add_pinned,
    omegaHaarCompletion_scale_pinned,omegaHaarCompletion_scale_pinned]
  apply omegaPinnedReal_ext
  exact omegaPinnedRealScale_add_potential r _ _

end Rootless
end LocalStar
