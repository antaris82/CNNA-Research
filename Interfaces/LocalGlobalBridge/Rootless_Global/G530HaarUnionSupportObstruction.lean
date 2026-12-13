import Rootless_Global.G528HaarDirectedEnergy
import Rootless_Global.G493RealSectorGlobalOrthogonality
import Rootless_Global.G295OneEdgeExactGlobalEnergy

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarStageCut_converges (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    TreeR.ConvergesTo (fun n => omegaRealEnergyOn (omegaHaarStagePotential root b x)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n)) (omegaHaarStageEnergy b x) := by
  have h := omegaHaarRealLift_cutEnergy_converges b root (natCast_pos (TreeN.zero_lt_succ _))
    (le_of_lt (omegaHaarBranching_sub_one_pos b)) TreeZ.zeroZ (TreeN.succ TreeN.zero)
    (TreeN.succ_ne_zero TreeN.zero) x.val
  rw [x.property] at h
  exact h

theorem omegaHaarStage_omittedEdge_zero (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n)) :
    omegaRealEdgeDrop (omegaHaarStagePotential root b x) e = 𝟘 :=
  omegaRealSectorOmittedEdge_zero _ root _ _
    (fun F hF => (omegaHaarStageEnergy_exact root b x).1 _ ⟨F,hF,rfl⟩)
    (omegaHaarStageCut_converges root b x) e he

theorem omegaHaarStage_incoming_zero (root : OmegaNode TreeN.zero) (b : TreeN) (x : OmegaHaarBalancedStage b) :
    omegaRealIncomingDrop (omegaHaarStagePotential root b x) root = 𝟘 :=
  omegaRealSectorIncomingRoot_zero _ root _ _
    (fun F hF => (omegaHaarStageEnergy_exact root b x).1 _ ⟨F,hF,rfl⟩)
    (omegaHaarStageCut_converges root b x)

theorem omegaHaarDirectedUnion_incoming_zero (root : OmegaNode TreeN.zero) (a : OmegaHaarDirectedUnion root) :
    omegaRealIncomingDrop (omegaHaarDirectedUnion_potential root a) root = 𝟘 := by
  induction a using Quotient.ind with
  | _ x => exact omegaHaarStage_incoming_zero root x.1 x.2

theorem omegaHaarDirectedUnion_outsideCone_zero (root : OmegaNode TreeN.zero) (a : OmegaHaarDirectedUnion root)
    (e : OmegaOrientedEdge TreeN.zero) (he : ¬ OmegaInCone TreeN.zero root e.1) :
    omegaRealEdgeDrop (omegaHaarDirectedUnion_potential root a) e = 𝟘 := by
  induction a using Quotient.ind with
  | _ x =>
    apply omegaHaarStage_omittedEdge_zero root x.1 x.2 e
    intro n hn
    obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero root _ n e hn
    apply he
    exact ⟨ArityEmbedding.wordOmega w, (congrArg Prod.fst hw).symm⟩

def OmegaHaarUnionEnergyApprox (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ a : OmegaHaarDirectedUnion root, ∀ F, NodupL F →
    omegaRealEnergyOn (fun v => U v + -omegaHaarDirectedUnion_potential root a v) F ≤ TreeR.ofQ (eps k)

theorem omegaHaarUnionEnergyApprox_zero_on (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaHaarUnionEnergyApprox root U) (e : OmegaOrientedEdge TreeN.zero)
    (he : ∀ a : OmegaHaarDirectedUnion root, omegaRealEdgeDrop (omegaHaarDirectedUnion_potential root a) e = 𝟘) :
    omegaRealEdgeDrop U e = 𝟘 := by
  apply (omegaRealEdgeCost_eq_zero_iff_drop_eq_zero U e).mp
  apply TreeR.le_antisymm _ (omegaRealEdgeCost_nonneg U e)
  apply TreeR.le_of_forall_le_add_eps
  intro k
  obtain ⟨a,ha⟩ := hU k
  have h := ha [e] ⟨fun h => h.elim,trivial⟩
  rw [omegaRealEnergyOn_singleton] at h
  unfold omegaRealEdgeCost at h
  rw [omegaRealEdgeDrop_sub,he a,neg_zero,add_zero] at h
  rw [zero_add]
  exact h

theorem omegaHaarUnionEnergyApprox_incoming_zero (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaHaarUnionEnergyApprox root U) : omegaRealIncomingDrop U root = 𝟘 :=
  omegaHaarUnionEnergyApprox_zero_on root U hU _ (fun a => omegaHaarDirectedUnion_incoming_zero root a)

theorem omegaHaarUnionEnergyApprox_outsideCone_zero (root : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaHaarUnionEnergyApprox root U) (e : OmegaOrientedEdge TreeN.zero)
    (he : ¬ OmegaInCone TreeN.zero root e.1) : omegaRealEdgeDrop U e = 𝟘 :=
  omegaHaarUnionEnergyApprox_zero_on root U hU e (fun a => omegaHaarDirectedUnion_outsideCone_zero root a e he)

end Rootless
end LocalStar
