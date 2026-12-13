import Rootless_Global.G530HaarUnionSupportObstruction
import Rootless_Global.G484HaarRealSectorCompatibility

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarConeEdge_hasCut (root : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero)
    (he : OmegaInCone TreeN.zero root e.1) :
    ∃ b n, InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n) := by
  obtain ⟨w,hw⟩ := he
  let b := ArityEmbedding.bound (e.2 :: w)
  let q := TreeN.succ (TreeN.succ b)
  have hb : TreeN.PathLE b q := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self b)) (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ b)))
  have hl (c : TreeN) (hc : InL c (e.2 :: w)) : TreeN.PathLT c q :=
    TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hc) hb
  let t := ArityEmbedding.liftWord q w (fun c hc => hl c (Or.inr hc))
  let d : Child q := ⟨e.2,hl e.2 (Or.inl rfl)⟩
  have ht : omegaSelectedWordNode TreeN.zero root t = e.1 := by
    unfold omegaSelectedWordNode
    dsimp only [t]
    rw [ArityEmbedding.wordOmega_liftWord]
    exact hw
  refine ⟨b,TreeN.succ (Word.depth t),?_⟩
  have hin := omegaSectorEdgeCut_contains TreeN.zero root q _ t d (TreeN.lt_succ_self _)
  have heq : omegaSelectedPrimitiveEdge TreeN.zero root t d = e := by
    change (omegaSelectedWordNode TreeN.zero root t,e.2) = e
    rw [ht]
  rw [heq] at hin
  exact hin

theorem omegaHaarConeEdgeCut_mono (root : OmegaNode TreeN.zero) (b d n m : TreeN)
    (hb : TreeN.PathLE b d) (hn : TreeN.PathLE n m) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n)) :
    InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ d)) m) := by
  have h := omegaSectorEdgeCut_embedding TreeN.zero root _ _ n (omegaHaarStageChildIncl b d hb) (fun _ => rfl) e he
  exact omegaSectorEdgeCut_nested TreeN.zero root _ n m hn e h

theorem omegaHaarConeProbe_hasCut (root : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : ∀ e, InL e F → OmegaInCone TreeN.zero root e.1) :
    ∃ b n, ∀ e, InL e F → InL e (omegaSectorEdgeCut TreeN.zero root (TreeN.succ (TreeN.succ b)) n) := by
  induction F with
  | nil => exact ⟨TreeN.zero,TreeN.zero,fun _ h => h.elim⟩
  | cons e F ih =>
    obtain ⟨b,n,hb⟩ := omegaHaarConeEdge_hasCut root e (hF e (Or.inl rfl))
    obtain ⟨d,m,hd⟩ := ih (fun a ha => hF a (Or.inr ha))
    refine ⟨TreeN.maxN b d,TreeN.maxN n m,?_⟩
    intro a ha
    cases ha with
    | inl he =>
      rw [he]
      exact omegaHaarConeEdgeCut_mono root b _ n _ (TreeN.le_maxN_left b d) (TreeN.le_maxN_left n m) e hb
    | inr h => exact omegaHaarConeEdgeCut_mono root d _ m _ (TreeN.le_maxN_right b d) (TreeN.le_maxN_right n m) a (hd a h)

end Rootless
end LocalStar
