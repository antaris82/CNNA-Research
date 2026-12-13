import Rootless_Global.G706HaarRegionalBoundaryObstruction

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r185ChildRegions (o : OmegaNode TreeN.zero) (b : TreeN) : R185Region :=
  fun a => ∃ c : Child (TreeN.succ (TreeN.succ b)), OmegaHaarAnchorLE a ⟨omegaStep TreeN.zero o c.idx,b⟩

theorem r185ChildAnchor_omits_parentEdge (o : OmegaNode TreeN.zero) (b c j : TreeN) :
    r185OmitRegion (o,j) ⟨omegaStep TreeN.zero o c,b⟩ := by
  intro n he
  obtain ⟨w,t,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero (omegaStep TreeN.zero o c) _ n _ he
  have hp := congrArg Prod.fst hw
  change o = omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o c) w at hp
  have hc := omegaSelectedDescendant_inCone (omegaStep TreeN.zero o c) (omegaSelectedChildIndices (TreeN.succ b)) _
    (omegaRegularSectorNode_selected (omegaStep TreeN.zero o c) (TreeN.succ b) w)
  change OmegaInCone TreeN.zero (omegaStep TreeN.zero o c) (omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o c) w) at hc
  rw [← hp] at hc
  exact omega_not_inCone_child_parent TreeN.zero o c hc

theorem r185ChildRegions_omits (o : OmegaNode TreeN.zero) (b j : TreeN) (a : OmegaHaarAnchorIndex)
    (h : r185ChildRegions o b a) : r185OmitRegion (o,j) a := by
  obtain ⟨c,hc⟩ := h
  exact r185OmitRegion_down (o,j) a _ hc (r185ChildAnchor_omits_parentEdge o b c.idx j)

theorem r185TernaryParent_nonadditive (p o : OmegaNode TreeN.zero) :
    ¬ r185RegionAlgebra p (r185ChildRegions o TreeN.one) (r181AlgebraClass p (.sector ⟨o,TreeN.one⟩)) := by
  let q := TreeN.succ (TreeN.succ TreeN.one)
  let i : Child q := Child.first (TreeN.zero_lt_succ _)
  let j : Child q := ⟨TreeN.succ TreeN.one,TreeN.lt_succ_self _⟩
  have hne : i.idx ≠ j.idx := fun he => TreeN.succ_ne_zero _ he.symm
  have he : (o,j.idx) ≠ (o,i.idx) := fun h => hne (congrArg Prod.snd h).symm
  apply r185RegionAlgebra_parent_obstruction p ⟨o,TreeN.one⟩ (o,j.idx) (o,i.idx) he _
    (fun a ha => r185ChildRegions_omits o TreeN.one j.idx a ha)
  have h := r183RootProjectorEntry p o TreeN.one i j
  rw [pt_ne hne] at h
  rw [h]
  intro hz
  exact r183TernaryOffdiagonal_scalar (TreeR.ofQ_injective (hz.trans TreeR.ofQ_zero.symm))

end Rootless
end LocalStar
