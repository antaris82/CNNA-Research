import Rootless_Global.G296BalancedShellCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaWordLevelSum_mul_left (b n : TreeN) (a : QStar)
    (f : Word (Child b) → QStar) :
    omegaWordLevelSum b n (fun w => a * f w) = a * omegaWordLevelSum b n f := by
  induction n generalizing f with
  | nil => rfl
  | cons x n ih =>
    cases x
    change FinSum.sumC b (fun c => omegaWordLevelSum b n (fun w => a * f (c :: w))) =
      a * FinSum.sumC b (fun c => omegaWordLevelSum b n (fun w => f (c :: w)))
    have h : FinSum.sumC b (fun c => omegaWordLevelSum b n (fun w => a * f (c :: w))) =
        FinSum.sumC b (fun c => a * omegaWordLevelSum b n (fun w => f (c :: w))) := by
      apply FinSum.sumC_congr
      intro c
      exact ih (fun w => f (c :: w))
    rw [h, FinSum.sumC_mul_left]

def omegaBalancedEdgeCost (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) : QStar :=
  omegaEdgeCost TreeN.zero (omegaBalancedSidePotential b z label amplitude)
    (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c)

theorem omegaBalancedEdgeCost_children (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    FinSum.sumC (TreeN.succ b) (fun d =>
      omegaBalancedEdgeCost b z label hl amplitude (c :: w) d) =
      inv (omegaNoteArity b) * omegaBalancedEdgeCost b z label hl amplitude w c := by
  have hc : FinSum.sumC (TreeN.succ b) (fun d =>
      omegaBalancedEdgeCost b z label hl amplitude (c :: w) d) =
      FinSum.sumC (TreeN.succ b) (fun _ =>
        (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) *
          amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w)))) *
        (omegaSectorLevelDrop b (TreeN.succ (Word.depth w)) 𝟙 *
          omegaSectorLevelDrop b (TreeN.succ (Word.depth w)) 𝟙)) := by
    apply FinSum.sumC_congr
    intro d
    exact omegaBalancedSide_selected_edge_cost_exact b z label hl amplitude (c :: w) d
  rw [hc, LocalStar.sumC_const]
  change omegaNoteArity b * _ = _
  unfold omegaBalancedEdgeCost
  rw [omegaBalancedSide_selected_edge_cost_exact, omegaSectorLevelDrop_succ]
  let A := amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w)))
  let D := omegaSectorLevelDrop b (Word.depth w) 𝟙
  change omegaNoteArity b * ((A * A) * ((inv (omegaNoteArity b) * D) *
    (inv (omegaNoteArity b) * D))) = inv (omegaNoteArity b) * ((A * A) * (D * D))
  rw [mul_mul_mul_comm (inv (omegaNoteArity b)) D (inv (omegaNoteArity b)) D,
    mul_left_comm (omegaNoteArity b) (A * A),
    ← mul_assoc (omegaNoteArity b) (inv (omegaNoteArity b) * inv (omegaNoteArity b)),
    ← mul_assoc (omegaNoteArity b) (inv (omegaNoteArity b)),
    LocalStar.mul_inv_self (omegaNoteArity_ne_zero b), one_mul,
    mul_left_comm (A * A)]

def omegaBalancedShellEnergy (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (n : TreeN) : QStar :=
  omegaEnergyOn TreeN.zero (omegaBalancedSidePotential b z label amplitude)
    (omegaSectorLevelEdges TreeN.zero (OmegaNode.side z label hl []) (TreeN.succ b) n)

theorem omegaBalancedShellEnergy_succ (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) (n : TreeN) :
    omegaBalancedShellEnergy b z label hl amplitude (TreeN.succ n) =
      inv (omegaNoteArity b) * omegaBalancedShellEnergy b z label hl amplitude n := by
  have he : ∀ k, omegaBalancedShellEnergy b z label hl amplitude k =
      omegaWordLevelSum (TreeN.succ b) k (fun w =>
        FinSum.sumC (TreeN.succ b) (fun c => omegaBalancedEdgeCost b z label hl amplitude w c)) := by
    intro k
    unfold omegaBalancedShellEnergy omegaEnergyOn omegaSectorLevelEdges
    rw [sumL_bindL, ← omegaSectorWords_sum]
    apply sumL_congr
    intro w _
    rw [sectorSumMap, FinSum.sumC_eq_fold, ← sumL_eq_sumList]
    rfl
  rw [he, he, omegaWordLevelSum_succ_front]
  have hh : omegaWordLevelSum (TreeN.succ b) n (fun w =>
      FinSum.sumC (TreeN.succ b) (fun c =>
        FinSum.sumC (TreeN.succ b) (fun d => omegaBalancedEdgeCost b z label hl amplitude (c :: w) d))) =
      omegaWordLevelSum (TreeN.succ b) n (fun w =>
        inv (omegaNoteArity b) * FinSum.sumC (TreeN.succ b)
          (fun c => omegaBalancedEdgeCost b z label hl amplitude w c)) := by
    apply omegaWordLevelSum_congr
    intro w
    rw [← FinSum.sumC_mul_left]
    apply FinSum.sumC_congr
    intro c
    exact omegaBalancedEdgeCost_children b z label hl amplitude w c
  rw [hh, omegaWordLevelSum_mul_left]

end Rootless
end LocalStar
