import Rootless_Global.G530HaarUnionSupportObstruction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarIncomingWitness (root : OmegaNode TreeN.zero) : OmegaNode TreeN.zero → TreeR QStar :=
  (omegaOneEdgeReal (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟙).potential

theorem omegaHaarIncomingWitness_exact (root : OmegaNode TreeN.zero) :
    TreeR.IsLUB (OmegaRealSampleEnergySet (omegaHaarIncomingWitness root)) 𝟙 := by
  have h := omegaOneEdgeReal_energy_isLUB (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟙
  rw [one_mul] at h
  exact h

theorem omegaHaarIncomingWitness_gap (root : OmegaNode TreeN.zero) (a : OmegaHaarDirectedUnion root) :
    omegaRealEnergyOn (fun v => omegaHaarIncomingWitness root v + -omegaHaarDirectedUnion_potential root a v)
      [(omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)] = 𝟙 := by
  rw [omegaRealEnergyOn_singleton]
  unfold omegaRealEdgeCost
  rw [omegaRealEdgeDrop_sub]
  have hz := omegaHaarDirectedUnion_incoming_zero root a
  unfold omegaRealIncomingDrop at hz
  rw [hz,neg_zero,add_zero]
  unfold omegaHaarIncomingWitness
  rw [omegaOneEdgeReal_drop,neg_mul_neg,one_mul]

theorem omegaHaarIncomingWitness_not_approx (root : OmegaNode TreeN.zero) :
    ¬ OmegaHaarUnionEnergyApprox root (omegaHaarIncomingWitness root) := by
  intro h
  have hz := omegaHaarUnionEnergyApprox_incoming_zero root _ h
  unfold omegaRealIncomingDrop omegaHaarIncomingWitness at hz
  rw [omegaOneEdgeReal_drop] at hz
  have he := congrArg (fun x : TreeR QStar => -x) hz
  rw [neg_neg,neg_zero] at he
  exact zero_ne_one he.symm

theorem omegaHaarUnion_not_dense (root : OmegaNode TreeN.zero) :
    ∃ U : OmegaNode TreeN.zero → TreeR QStar,
      TreeR.IsLUB (OmegaRealSampleEnergySet U) 𝟙 ∧ ¬ OmegaHaarUnionEnergyApprox root U :=
  ⟨omegaHaarIncomingWitness root,omegaHaarIncomingWitness_exact root,omegaHaarIncomingWitness_not_approx root⟩

theorem omegaHaarUnion_allAnchorsApprox_constant (U : OmegaNode TreeN.zero → TreeR QStar)
    (h : ∀ root, OmegaHaarUnionEnergyApprox root U) (anchor : OmegaNode TreeN.zero) :
    ∀ v, U v = U anchor := by
  apply (omegaRealZeroGradient_iff_constant U anchor).mp
  intro e
  obtain ⟨v,c⟩ := e
  have hz := omegaHaarUnionEnergyApprox_incoming_zero (omegaStep TreeN.zero v c) U (h _)
  unfold omegaRealIncomingDrop at hz
  rw [omegaParent_step,omegaIncoming_step] at hz
  exact hz

end Rootless
end LocalStar
