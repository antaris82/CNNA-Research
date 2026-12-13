import Rootless_Global.G536HaarMovingAnchorClosure

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

structure OmegaHaarAnchorIndex where
  root : OmegaNode TreeN.zero
  b : TreeN

def OmegaHaarAnchorLE (a d : OmegaHaarAnchorIndex) : Prop :=
  TreeN.PathLE a.b d.b ∧ OmegaSelectedWordReach TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) a.root

theorem omegaHaarAnchorLE_refl (a : OmegaHaarAnchorIndex) : OmegaHaarAnchorLE a a :=
  ⟨TreeN.le_refl _,OmegaSelectedWordReach.origin⟩

theorem omegaHaarSelectedReach_extend (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (v : OmegaNode TreeN.zero)
    (hv : OmegaSelectedWordReach TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) v) :
    OmegaSelectedWordReach TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) v := by
  induction hv with
  | origin => exact h.2
  | next v _ c ih => exact OmegaSelectedWordReach.next v ih (omegaHaarStageChildIncl a.b d.b h.1 c)

theorem omegaHaarAnchorLE_trans (a d s : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (g : OmegaHaarAnchorLE d s) : OmegaHaarAnchorLE a s :=
  ⟨TreeN.le_trans h.1 g.1,omegaHaarSelectedReach_extend d s g a.root h.2⟩

theorem omegaHaarAnchorLE_common (a d : OmegaHaarAnchorIndex) :
    ∃ s : OmegaHaarAnchorIndex, OmegaHaarAnchorLE a s ∧ OmegaHaarAnchorLE d s := by
  obtain ⟨z,hz⟩ := omega_finite_common_ancestor [a.root,d.root]
  obtain ⟨u,hu⟩ := hz a.root (Or.inl rfl)
  obtain ⟨v,hv⟩ := hz d.root (Or.inr (Or.inl rfl))
  let b := TreeN.maxN (TreeN.maxN a.b d.b) (TreeN.maxN (ArityEmbedding.bound u) (ArityEmbedding.bound v))
  let q := TreeN.succ (TreeN.succ b)
  let s : OmegaHaarAnchorIndex := ⟨OmegaNode.spine z,b⟩
  have hb : TreeN.PathLE b q := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self b)) (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ b)))
  have hbu : TreeN.PathLE (ArityEmbedding.bound u) q := TreeN.le_trans (TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_right _ _)) hb
  have hbv : TreeN.PathLE (ArityEmbedding.bound v) q := TreeN.le_trans (TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_right _ _)) hb
  let U := ArityEmbedding.liftWord q u (fun c hc => TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hc) hbu)
  let V := ArityEmbedding.liftWord q v (fun c hc => TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hc) hbv)
  refine ⟨s,⟨TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_left _ _),?_⟩,
    ⟨TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_left _ _),?_⟩⟩
  · apply (omegaSelectedWordReach_iff_image TreeN.zero s.root q a.root).mpr
    refine ⟨U,?_⟩
    unfold omegaSelectedWordNode
    dsimp only [U,s]
    rw [ArityEmbedding.wordOmega_liftWord]
    exact hu
  · apply (omegaSelectedWordReach_iff_image TreeN.zero s.root q d.root).mpr
    refine ⟨V,?_⟩
    unfold omegaSelectedWordNode
    dsimp only [V,s]
    rw [ArityEmbedding.wordOmega_liftWord]
    exact hv

theorem omegaHaarAnchorLE_edgeCovered (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    ∃ m, InL e (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) m) := by
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero a.root _ n e he
  have hv := (omegaSelectedWordReach_iff_image TreeN.zero a.root _ (omegaSelectedWordNode TreeN.zero a.root w)).mpr ⟨w,rfl⟩
  obtain ⟨t,ht⟩ := (omegaSelectedWordReach_iff_image TreeN.zero d.root _ _).mp
    (omegaHaarSelectedReach_extend a d h _ hv)
  let k := omegaHaarStageChildIncl a.b d.b h.1 c
  refine ⟨TreeN.succ (Word.depth t),?_⟩
  have hin := omegaSectorEdgeCut_contains TreeN.zero d.root _ _ t k (TreeN.lt_succ_self _)
  have heq : omegaSelectedPrimitiveEdge TreeN.zero d.root t k = e := by
    rw [hw]
    change (omegaSelectedWordNode TreeN.zero d.root t,c.idx) = (omegaSelectedWordNode TreeN.zero a.root w,c.idx)
    rw [ht]
  rw [heq] at hin
  exact hin

theorem omegaHaarAnchorLE_probeCovered (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (n : TreeN) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ e, InL e F → InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    ∃ m, ∀ e, InL e F → InL e (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) m) := by
  induction F with
  | nil => exact ⟨TreeN.zero,fun _ he => he.elim⟩
  | cons e F ih =>
    obtain ⟨m,hm⟩ := omegaHaarAnchorLE_edgeCovered a d h n e (hF e (Or.inl rfl))
    obtain ⟨l,hl⟩ := ih (fun f hf => hF f (Or.inr hf))
    refine ⟨TreeN.maxN m l,?_⟩
    intro f hf
    cases hf with
    | inl he =>
      rw [he]
      exact omegaSectorEdgeCut_nested TreeN.zero d.root _ m _ (TreeN.le_maxN_left _ _) e hm
    | inr hf => exact omegaSectorEdgeCut_nested TreeN.zero d.root _ l _ (TreeN.le_maxN_right _ _) f (hl f hf)

end Rootless
end LocalStar
