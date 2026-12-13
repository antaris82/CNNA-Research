import Rootless_Global.G266PrimitiveSectorLevels

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSelectedWordNode_embedding (axis : TreeN) (root : OmegaNode axis)
    (q r : TreeN) (ι : Child q → Child r) (hι : ∀ c, (ι c).idx = c.idx)
    (w : Word (Child q)) :
    omegaSelectedWordNode axis root (ArityEmbedding.mapWord ι w) = omegaSelectedWordNode axis root w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [ArityEmbedding.mapWord_cons, omegaSelectedWordNode_cons, omegaSelectedWordNode_cons, ih, hι]

theorem omegaSelectedPrimitiveEdge_embedding (axis : TreeN) (root : OmegaNode axis)
    (q r : TreeN) (ι : Child q → Child r) (hι : ∀ c, (ι c).idx = c.idx)
    (w : Word (Child q)) (c : Child q) :
    omegaSelectedPrimitiveEdge axis root (ArityEmbedding.mapWord ι w) (ι c) =
      omegaSelectedPrimitiveEdge axis root w c := by
  change (omegaSelectedWordNode axis root (ArityEmbedding.mapWord ι w), (ι c).idx) =
    (omegaSelectedWordNode axis root w, c.idx)
  rw [omegaSelectedWordNode_embedding axis root q r ι hι w, hι]

theorem omegaSectorEdgeCut_embedding (axis : TreeN) (root : OmegaNode axis)
    (q r n : TreeN) (ι : Child q → Child r) (hι : ∀ c, (ι c).idx = c.idx)
    (e : OmegaOrientedEdge axis) (he : InL e (omegaSectorEdgeCut axis root q n)) :
    InL e (omegaSectorEdgeCut axis root r n) := by
  obtain ⟨w,c,hw,rfl⟩ := omegaSectorEdgeCut_member axis root q n e he
  rw [← omegaSelectedPrimitiveEdge_embedding axis root q r ι hι w c]
  apply omegaSectorEdgeCut_contains
  rw [ArityEmbedding.depth_mapWord]
  exact hw

theorem omegaSectorEnergy_embedding (axis : TreeN) (root : OmegaNode axis)
    (q r n : TreeN) (ι : Child q → Child r) (hι : ∀ c, (ι c).idx = c.idx)
    (U : OmegaNode axis → QStar) :
    omegaEnergyOn axis U (omegaSectorEdgeCut axis root q n) ≤
      omegaEnergyOn axis U (omegaSectorEdgeCut axis root r n) := by
  unfold omegaEnergyOn
  apply sectorSum_le_cover _ _ _ (omegaSectorEdgeCut_nodup axis root q n)
    (omegaSectorEdgeCut_nodup axis root r n)
  · intro e
    exact mul_self_nonneg _
  · intro e he hnot
    exact (hnot (omegaSectorEdgeCut_embedding axis root q r n ι hι e he)).elim

theorem omegaSectorEnergy_succ (axis : TreeN) (root : OmegaNode axis)
    (q n : TreeN) (U : OmegaNode axis → QStar) :
    omegaEnergyOn axis U (omegaSectorEdgeCut axis root q n) ≤
      omegaEnergyOn axis U (omegaSectorEdgeCut axis root (TreeN.succ q) n) :=
  omegaSectorEnergy_embedding axis root q (TreeN.succ q) n ArityEmbedding.letterSucc (fun _ => rfl) U

end Rootless
end LocalStar
