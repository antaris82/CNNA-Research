import Rootless_Global.G667HaarFiniteRationalSectorTwist
import Rootless_Global.G530HaarUnionSupportObstruction
import Rootless_Global.G505FiniteGradientCylinder
import Rootless_Global.G598HaarHalfAnglePlane

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r178FiniteSupported (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∀ e, ¬ InL e F → r164EdgeCoord p U e = 𝟘

theorem r178Stage_boundary_far_zero (a : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ e, ¬ InL e F → omegaRealEdgeDrop (omegaHaarStagePotential a.root a.b x) e = 𝟘)
    (n : TreeN) (hn : TreeN.PathLE (omegaFiniteGradientCylinderDepth a.root F) n) :
    omegaRealSectorBoundary (TreeN.succ (TreeN.succ a.b)) a.root (omegaHaarStagePotential a.root a.b x)
      (omegaHaarStagePotential a.root a.b x) (TreeN.succ n) = 𝟘 := by
  unfold omegaRealSectorBoundary
  apply SComplex.sumRL_eq_zero
  intro w hw
  have hd := omegaSectorWords_depth _ _ w hw
  cases w with
  | nil => cases hd
  | cons c w =>
    have ht : Word.depth w = n := congrArg (fun t : TreeN => match t with | [] => [] | _ :: r => r) hd
    change omegaRealIncomingDrop (omegaHaarStagePotential a.root a.b x)
      (omegaStep TreeN.zero (omegaSelectedWordNode TreeN.zero a.root w) c.idx) * _ = 𝟘
    have hn' : TreeN.PathLE (omegaFiniteGradientCylinderDepth a.root F) (Word.depth w) := by rw [ht]; exact hn
    rw [omegaRealIncomingDrop_step,hF _ (omegaFiniteGradientCylinder_edge_outside _ a.root F w c hn'),zero_mul]

theorem r178Stage_cut_far_zero (a : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ e, ¬ InL e F → omegaRealEdgeDrop (omegaHaarStagePotential a.root a.b x) e = 𝟘)
    (n : TreeN) (hn : TreeN.PathLE (omegaFiniteGradientCylinderDepth a.root F) n) :
    omegaRealEnergyOn (omegaHaarStagePotential a.root a.b x)
      (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) (TreeN.succ n)) = 𝟘 := by
  let U := omegaHaarStagePotential a.root a.b x
  have hK : ∀ v, omegaRealSelectedNodeKirchhoff U v (omegaSelectedChildIndices (TreeN.succ a.b)) := by
    intro v
    exact omegaHaarRealLift_selectedKirchhoff a.b a.root v _ _ _ _ _ x.val
  change omegaRealPrimitiveCross (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) (TreeN.succ n)) U U = 𝟘
  rw [omegaRealSector_cut_green (TreeN.succ a.b) a.root U U hK,
    show omegaRealIncomingDrop U a.root = 𝟘 from omegaHaarStage_incoming_zero a.root a.b x,
    show omegaRealSectorBoundary _ a.root U U (TreeN.succ n) = 𝟘 from r178Stage_boundary_far_zero a x F hF n hn,
    zero_mul,neg_zero,zero_add]

theorem r178Stage_finite_energy_zero (a : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b)
    (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ e, ¬ InL e F → omegaRealEdgeDrop (omegaHaarStagePotential a.root a.b x) e = 𝟘) :
    omegaHaarStageEnergy a.b x = 𝟘 := by
  apply TreeR.limit_unique (omegaHaarStageCut_converges a.root a.b x)
  intro k
  refine ⟨TreeN.succ (omegaFiniteGradientCylinderDepth a.root F),fun n hn => ?_⟩
  cases n with
  | nil => cases hn
  | cons c n =>
    cases c
    have ht : TreeN.PathLE (omegaFiniteGradientCylinderDepth a.root F) n := by cases hn with | succ_le _ _ h => exact h
    change TreeR.RClose (omegaRealEnergyOn (omegaHaarStagePotential a.root a.b x) (omegaSectorEdgeCut TreeN.zero a.root
      (TreeN.succ (TreeN.succ a.b)) (TreeN.succ n))) 𝟘 (eps k)
    rw [r178Stage_cut_far_zero a x F hF n ht]
    exact TreeR.rclose_self 𝟘 (eps (K := QStar) k) (eps_nonneg (K := QStar) k)

theorem r178Sector_finite_output_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaHaarNamedEnergyCompletion p)
    (hF : r178FiniteSupported p F (omegaHaarCompletion_reminimize p a U)) :
    omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p := by
  let V := omegaHaarCompletion_reminimize p a U
  let x := omegaHaarCompletion_sectorStage p a U
  have hs : ∀ e, ¬ InL e F → omegaRealEdgeDrop (omegaHaarStagePotential a.root a.b x) e = 𝟘 := by
    intro e he
    have h := hF e he
    change r164EdgeCoord p (omegaHaarCompletion_reminimize p a U) e = 𝟘 at h
    rw [r164EdgeCoord_drop,omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge] at h
    exact h
  apply (omegaHaarCompletion_pair_definite p V).mp
  rw [omegaHaarCompletion_pair_self,show omegaHaarCompletion_energy p V = omegaHaarStageEnergy a.b x from omegaHaarCompletion_reminimize_energy p a U]
  exact r178Stage_finite_energy_zero a x F hs

theorem r178Sector_finite_fixed_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaHaarNamedEnergyCompletion p)
    (hF : r178FiniteSupported p F U) (h : omegaHaarCompletion_reminimize p a U = U) :
    U = omegaHaarCompletion_zero p := by
  have hx : r178FiniteSupported p F (omegaHaarCompletion_reminimize p a U) := by rw [h]; exact hF
  exact h.symm.trans (r178Sector_finite_output_zero p a F U hx)

theorem r178Sector_finite_reflection_kernel (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaHaarNamedEnergyCompletion p)
    (hF : r178FiniteSupported p F U) :
    r178FiniteSupported p F (omegaHaarCompletion_reflection p a U) ↔
      omegaHaarCompletion_reminimize p a U = omegaHaarCompletion_zero p := by
  constructor
  · intro h
    apply r178Sector_finite_output_zero p a F U
    intro e he
    have hh := h e he
    change omegaHaarCompletion_pair p (omegaHaarCompletion_reflection p a U) (r163EdgeUnit p e) = 𝟘 at hh
    rw [omegaHaarCompletion_pair_comm p (omegaHaarCompletion_reflection p a U) (r163EdgeUnit p e),omegaHaarCompletion_pair_reflection_right,
      omegaHaarCompletion_pair_comm p (r163EdgeUnit p e) U] at hh
    change omegaRealTwo * omegaHaarCompletion_pair p (r163EdgeUnit p e) (omegaHaarCompletion_reminimize p a U) + -r164EdgeCoord p U e = 𝟘 at hh
    rw [hF e he,neg_zero,add_zero,omegaHaarCompletion_pair_comm p (r163EdgeUnit p e) (omegaHaarCompletion_reminimize p a U)] at hh
    have htwo : omegaRealTwo ≠ 𝟘 := by
      intro hz
      have h1 := r165Two_half
      rw [hz,zero_mul] at h1
      exact TreeR.zero_ne_one h1
    exact TreeR.eq_zero_of_mul_eq_zero_of_ne htwo hh
  · intro h e he
    change omegaHaarCompletion_pair p (omegaHaarCompletion_reflection p a U) (r163EdgeUnit p e) = 𝟘
    rw [omegaHaarCompletion_pair_comm p (omegaHaarCompletion_reflection p a U) (r163EdgeUnit p e),omegaHaarCompletion_pair_reflection_right,h,
      omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,omegaHaarCompletion_pair_comm]
    change -r164EdgeCoord p U e = 𝟘
    rw [hF e he,neg_zero]

theorem r178Sector_finite_reflection_noninvariant (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (F : List (OmegaOrientedEdge TreeN.zero)) (U : OmegaHaarNamedEnergyCompletion p)
    (hF : r178FiniteSupported p F U)
    (hn : omegaHaarCompletion_reminimize p a U ≠ omegaHaarCompletion_zero p) :
    ¬ r178FiniteSupported p F (omegaHaarCompletion_reflection p a U) :=
  fun h => hn ((r178Sector_finite_reflection_kernel p a F U hF).mp h)

end Rootless
end LocalStar
