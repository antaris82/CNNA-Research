import Rootless_Global.G274BalancedPrimitiveShell
import Rootless_Global.G286SelectedCylinderCurrent

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaBalancedCylinderCurrent (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) : QStar :=
  omegaEdgeDrop TreeN.zero (omegaBalancedSidePotential b z label amplitude)
    (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c)

theorem omegaBalancedCylinderCurrent_exact (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    omegaBalancedCylinderCurrent b z label hl amplitude w c =
      amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) *
        omegaSectorLevelDrop b (Word.depth w) 𝟙 :=
  omegaBalancedSide_selected_edge_drop_exact b z label hl amplitude w c

theorem omegaBalancedCylinderCurrent_children (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    FinSum.sumC (TreeN.succ b) (fun d =>
      omegaBalancedCylinderCurrent b z label hl amplitude (c :: w) d) =
      omegaBalancedCylinderCurrent b z label hl amplitude w c := by
  have hc : FinSum.sumC (TreeN.succ b) (fun d =>
      omegaBalancedCylinderCurrent b z label hl amplitude (c :: w) d) =
      FinSum.sumC (TreeN.succ b) (fun _ =>
        amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) *
          omegaSectorLevelDrop b (TreeN.succ (Word.depth w)) 𝟙) := by
    apply FinSum.sumC_congr
    intro d
    rw [omegaBalancedCylinderCurrent_exact]
    rfl
  rw [hc, LocalStar.sumC_const, omegaBalancedCylinderCurrent_exact,
    omegaSectorLevelDrop_succ]
  change omegaNoteArity b * (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))) *
    (inv (omegaNoteArity b) * omegaSectorLevelDrop b (Word.depth w) 𝟙)) = _
  rw [mul_left_comm (omegaNoteArity b),
    ← mul_assoc (omegaNoteArity b) (inv (omegaNoteArity b)),
    LocalStar.mul_inv_self (omegaNoteArity_ne_zero b), one_mul]

theorem omegaBalancedCylinderCurrent_root_sum (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘) :
    FinSum.sumC (TreeN.succ b) (fun c =>
      omegaBalancedCylinderCurrent b z label hl amplitude [] c) = 𝟘 := by
  change omegaBalancedRootCurrent b z label hl amplitude = 𝟘
  exact omegaBalancedRootCurrent_zero b z label hl amplitude hbal

end Rootless
end LocalStar
