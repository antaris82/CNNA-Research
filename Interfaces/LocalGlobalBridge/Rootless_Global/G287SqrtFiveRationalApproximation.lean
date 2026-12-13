import Rootless_Global.G284IrrationalEnergyElement

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaSqrtFiveRationalStage (v : OmegaNode TreeN.zero) (c n : TreeN) :
    OmegaNode TreeN.zero → QStar :=
  omegaScale TreeN.zero (omegaSqrtFiveSeq n) (omegaOneEdgeUnit v c)

theorem omegaSqrtFiveRationalStage_bounded (v : OmegaNode TreeN.zero)
    (c n : TreeN) : omegaBoundedEnergy TreeN.zero (omegaSqrtFiveRationalStage v c n) := by
  obtain ⟨E, hE⟩ := omegaOneEdgeUnit_bounded v c
  exact ⟨_, omegaEnergyBound_scale TreeN.zero (omegaSqrtFiveSeq n)
    (omegaOneEdgeUnit v c) E hE⟩

theorem omegaSqrtFiveRationalStage_anchor (v : OmegaNode TreeN.zero)
    (c n : TreeN) : omegaSqrtFiveRationalStage v c n v = 𝟘 := by
  change omegaSqrtFiveSeq n * omegaOneEdgeUnit v c v = 𝟘
  rw [omegaOneEdgeUnit_parent, mul_zero]

theorem omegaSqrtFiveRationalStage_pointwise (v w : OmegaNode TreeN.zero)
    (c : TreeN) :
    TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaSqrtFiveRationalStage v c n w +
        -omegaSqrtFiveRationalStage v c n v))
      ((omegaSqrtFiveEdge v c).potential w) := by
  have hs : TreeR.ConvergesTo
      (fun n => TreeR.ofQ (omegaSqrtFiveSeq n)) omegaSqrtFiveReal :=
    TreeR.ofQ_seq_converges omegaSqrtFiveCSeq
  have hu : TreeR.ConvergesTo
      (fun _ : TreeN => TreeR.ofQ (omegaOneEdgeUnit v c w))
      (TreeR.ofQ (omegaOneEdgeUnit v c w)) :=
    TreeR.ofQ_seq_converges (TOField.constSeq (omegaOneEdgeUnit v c w))
  have hp := TreeR.converges_mul hs hu
  have hf : (fun n => TreeR.ofQ (omegaSqrtFiveRationalStage v c n w +
      -omegaSqrtFiveRationalStage v c n v)) =
      (fun n => TreeR.ofQ (omegaSqrtFiveSeq n) *
        TreeR.ofQ (omegaOneEdgeUnit v c w)) := by
    funext n
    rw [omegaSqrtFiveRationalStage_anchor, neg_zero, add_zero]
    change TreeR.ofQ (omegaSqrtFiveSeq n * omegaOneEdgeUnit v c w) = _
    exact TreeR.ofQ_mul _ _
  rw [hf]
  change TreeR.ConvergesTo _
    (omegaSqrtFiveReal * (TreeR.ofQ (omegaOneEdgeUnit v c w) +
      -TreeR.ofQ (omegaOneEdgeUnit v c v)))
  rw [omegaOneEdgeUnit_parent, TreeR.ofQ_zero, neg_zero, add_zero]
  exact hp

theorem omegaSqrtFiveRationalStage_limit_identified
    (v w : OmegaNode TreeN.zero) (c : TreeN) (μ : TreeN → TreeN)
    (hμ : OmegaGeneralEnergyCauchy (omegaSqrtFiveRationalStage v c) μ) :
    omegaGeneralLimitPotential (omegaSqrtFiveRationalStage v c) μ hμ v w =
      (omegaSqrtFiveEdge v c).potential w :=
  TreeR.limit_unique
    (omegaGeneralLimitPotential_converges (omegaSqrtFiveRationalStage v c) μ hμ v w)
    (omegaSqrtFiveRationalStage_pointwise v w c)

end Rootless
end LocalStar
