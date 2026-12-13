import Phase3_0009.PairMasks
import Phase3_0008.PairSpace
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RankOneSupport
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import ConsolidatedR84.SqrtTotal
import Rootless_Global.G570HaarAngleEigenplane
import Rootless_Global.G571HaarComplexSpectralFiber
import Rootless_Global.G572HaarSpectralCliffordPlane
import Phase3_0013.OrderedPair

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3m_spectral_normalizer_nonneg (l : QStar) : (𝟘 : TreeR QStar) ≤ r240RationalNormalizer l :=
  r84C_sqrtR_nonneg _

theorem p3m_spectral_innovation_sign {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d) :
    r252V D = omegaHaarCompletion_scale o D.r (omegaHaarCompletion_neg o (omegaHaarAngleTransverse o d D.l D.U)) := by
  unfold r252V r252J omegaHaarSpectralComplex
  rw [omegaHaarAngleMode_commutator o a d D.l D.U D.mode]

theorem p3m_path_normalizer_nonneg (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) : (𝟘 : TreeR QStar) ≤ (r252PathData o b d h x ρ).r :=
  p3m_spectral_normalizer_nonneg _

def p3mForwardSpectralJ {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d) (X : R174Vector o) : R174Vector o :=
  omegaHaarCompletion_neg o (r252J D X)

def p3mInnovationFrame {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d) (s t : TreeR QStar) : R174Vector o :=
  r252Plane D s (-t)

theorem p3m_innovation_frame_J {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d) (s t : TreeR QStar) :
    p3mForwardSpectralJ D (p3mInnovationFrame D s t) = p3mInnovationFrame D (-t) s := by
  unfold p3mForwardSpectralJ p3mInnovationFrame
  rw [r252_J_plane,neg_neg]
  exact omegaHaarSpectralPlane_neg o a d D.r D.U t s

theorem p3m_innovation_frame_injective {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d) (s t u v : TreeR QStar)
    (h : p3mInnovationFrame D s t = p3mInnovationFrame D u v) : s = u ∧ t = v := by
  obtain ⟨hs,ht⟩ := r252_plane_injective D s (-t) u (-v) h
  have hv := congrArg (fun z : TreeR QStar => -z) ht
  rw [neg_neg,neg_neg] at hv
  exact ⟨hs,hv⟩

theorem p3m_spectral_frame_square {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d) (s t : TreeR QStar) :
    p3mForwardSpectralJ D (p3mForwardSpectralJ D (p3mInnovationFrame D s t)) = p3mInnovationFrame D (-s) (-t) := by
  rw [p3m_innovation_frame_J,p3m_innovation_frame_J]

theorem p3m_spectral_pair_coordinate_bridge {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d)
    (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) (s t : TreeR QStar) :
    p3mForwardSpectralJ D (p3mInnovationFrame D s t) = p3mInnovationFrame D (-t) s ∧
    p3hPairJ o b x ρ (p3mPairFrame o b x ρ n s t) = p3mPairFrame o b x ρ n (-t) s :=
  ⟨p3m_innovation_frame_J D s t,p3m_pair_frame_J o b x ρ n s t⟩

def p3mPairToInnovation {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d)
    (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) (A : P3hPairSpace o b x ρ) : R174Vector o :=
  p3mInnovationFrame D (p3iPairCoefficient o b x ρ A (p3gTwice n))
    (p3iPairCoefficient o b x ρ A (TreeN.succ (p3gTwice n)))

theorem p3m_pair_to_innovation_intertwine {o : OmegaNode TreeN.zero} {a d : OmegaHaarAnchorIndex} (D : R252RankData o a d)
    (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) (A : P3hPairSpace o b x ρ) :
    p3mPairToInnovation D b x ρ n (p3hPairJ o b x ρ A) = p3mForwardSpectralJ D (p3mPairToInnovation D b x ρ n A) := by
  unfold p3mPairToInnovation
  rw [p3i_pair_J_even,p3i_pair_J_odd,p3m_innovation_frame_J]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3m_spectral_normalizer_nonneg
#print axioms LocalStar.Rootless.p3m_spectral_innovation_sign
#print axioms LocalStar.Rootless.p3m_path_normalizer_nonneg
#print axioms LocalStar.Rootless.p3mForwardSpectralJ
#print axioms LocalStar.Rootless.p3mInnovationFrame
#print axioms LocalStar.Rootless.p3m_innovation_frame_J
#print axioms LocalStar.Rootless.p3m_innovation_frame_injective
#print axioms LocalStar.Rootless.p3m_spectral_frame_square
#print axioms LocalStar.Rootless.p3m_spectral_pair_coordinate_bridge
#print axioms LocalStar.Rootless.p3mPairToInnovation
#print axioms LocalStar.Rootless.p3m_pair_to_innovation_intertwine
