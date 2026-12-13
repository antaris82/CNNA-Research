import Rootless_Global.G409RealNullClosure
import Rootless_Global.G347SelectedTraceCutObstruction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSectorCut_incoming_not_mem (root : OmegaNode TreeN.zero) (b n : TreeN) :
    ¬ InL (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) := by
  intro he
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero root (TreeN.succ b) n _ he
  have hp := congrArg Prod.fst hw
  change omegaParent TreeN.zero root = omegaSelectedWordNode TreeN.zero root w at hp
  have hc := omegaSelectedDescendant_inCone root (omegaSelectedChildIndices b) _
    (omegaRegularSectorNode_selected root b w)
  change OmegaInCone TreeN.zero root (omegaSelectedWordNode TreeN.zero root w) at hc
  rw [← hp] at hc
  have ho := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at ho
  exact ho hc

theorem omegaRootCone_error_cut (root : OmegaNode TreeN.zero) (b n : TreeN)
    (V : OmegaNode TreeN.zero → QStar) :
    omegaEnergyOn TreeN.zero (fun x => omegaRootConeIndicator root x + -V x)
      (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) =
    omegaEnergyOn TreeN.zero V (omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) n) := by
  unfold omegaEnergyOn
  apply sumL_congr
  intro e he
  have hn : e ≠ (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root) := by
    intro h
    exact omegaSectorCut_incoming_not_mem root b n (h ▸ he)
  have hd := omegaPrimitiveCutPotential_noExterior (omegaParent TreeN.zero root)
    (omegaIncoming TreeN.zero root) 𝟘 𝟙 e hn
  change omegaEdgeDrop TreeN.zero (omegaRootConeIndicator root) e = 𝟘 at hd
  unfold omegaEdgeCost
  rw [omegaEdgeDrop_sub_potentials,hd,zero_add,neg_mul_neg]

theorem omegaFiniteVariation_cone_distance_probe (root : OmegaNode TreeN.zero) (b : TreeN)
    (V : OmegaNode TreeN.zero → QStar)
    (hV : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) V) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧
      (𝟙 + -V root)*(𝟙 + -V root) +
        (natCast (TreeN.succ b) + -𝟙)*(V root*V root) ≤
      omegaEnergyOn TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) F := by
  obtain ⟨hout,_,S,_,hz⟩ := (omegaFiniteCoMoving_intrinsic_iff root (omegaSelectedChildIndices b)
    (omegaSelectedChildIndices_nodup b) V).mp hV
  let N := omegaFiniteCutBound (omegaUnarySelectedRay root TreeN.zero) S
  let A := omegaSectorEdgeCut TreeN.zero root (TreeN.succ b) N
  let e := (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
  have hleaf : ∀ w, InL w (omegaSectorWords (TreeN.succ b) N) → V (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
    intro w hw
    apply hz _ (omegaRegularSectorNode_selected root b w)
    intro hm
    exact omegaRegularSectorNode_avoids_finite root _ (TreeN.succ b) S hm w
      (omegaSectorWords_depth _ _ _ hw) rfl
  have hcap := omegaSectorCapacity_cut TreeN.zero root (TreeN.succ b) N
    (natCast_pos (TreeN.zero_lt_succ b)) V 𝟘 hleaf
  rw [neg_zero,add_zero] at hcap
  have ho := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
  rw [omegaStep_parent] at ho
  have hvp := hout _ ho
  have hd : omegaEdgeDrop TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) e = -(𝟙 + -V root) := by
    rw [omegaEdgeDrop_sub_potentials]
    change omegaEdgeDrop TreeN.zero
      (omegaPrimitiveCutPotential (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root) 𝟘 𝟙) e +
      -(V (omegaParent TreeN.zero root) + -V (omegaStep TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root))) = _
    rw [omegaPrimitiveCutPotential_drop,omegaStep_parent,hvp,zero_add,zero_add,neg_neg,neg_add,neg_neg]
  refine ⟨e::A,⟨omegaSectorCut_incoming_not_mem root b N,omegaSectorEdgeCut_nodup _ _ _ _⟩,?_⟩
  change _ ≤ omegaEdgeCost TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) e +
    omegaEnergyOn TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) A
  unfold omegaEdgeCost
  rw [hd,neg_mul_neg,omegaRootCone_error_cut]
  exact add_le_add_left _ hcap

theorem omegaFiniteVariation_cone_distance_lower (root : OmegaNode TreeN.zero) (b : TreeN)
    (V : OmegaNode TreeN.zero → QStar)
    (hV : OmegaFiniteSelectedVariation root (omegaSelectedChildIndices b) V)
    (M : QStar) (hM : omegaEnergyBound TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) M) :
    (natCast (TreeN.succ b) + -𝟙) * inv (natCast (TreeN.succ b)) ≤ M := by
  let q := natCast (K := QStar) (TreeN.succ b)
  let p := q + -𝟙
  have hq : 𝟘 < q := natCast_pos (TreeN.zero_lt_succ b)
  have h := omegaCapacity_scaled_branch p 𝟙 (V root)
  have hp : 𝟙+p=q := by dsimp only [p]; rw [add_left_comm,add_neg_cancel,add_zero]
  rw [one_mul,mul_one,hp] at h
  have hs := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos hq)) h
  rw [inv_mul_mul_self (ne_zero_of_pos hq),mul_comm (inv q) p] at hs
  obtain ⟨F,hF,hcap⟩ := omegaFiniteVariation_cone_distance_probe root b V hV
  exact le_trans hs (le_trans hcap (hM F hF))

end Rootless
end LocalStar
