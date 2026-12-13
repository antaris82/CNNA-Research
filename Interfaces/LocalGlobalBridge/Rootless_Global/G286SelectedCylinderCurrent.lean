import Rootless_Global.G277HarmonicShellFluxEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSelectedCylinderCurrent (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) : QStar :=
  omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
    (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c)

theorem omegaSelectedCylinderCurrent_exact (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    omegaSelectedCylinderCurrent b z label hl amplitude w c =
      omegaSectorLevelDrop b (Word.depth w) amplitude := by
  unfold omegaSelectedCylinderCurrent omegaSectorLevelDrop
  exact omegaMatchedSide_selected_edge_drop b z label hl amplitude w c

theorem omegaSelectedCylinderCurrent_children (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word (Child (TreeN.succ b))) (c : Child (TreeN.succ b)) :
    FinSum.sumC (TreeN.succ b) (fun d =>
      omegaSelectedCylinderCurrent b z label hl amplitude (c :: w) d) =
      omegaSelectedCylinderCurrent b z label hl amplitude w c := by
  have hc : FinSum.sumC (TreeN.succ b) (fun d =>
      omegaSelectedCylinderCurrent b z label hl amplitude (c :: w) d) =
      FinSum.sumC (TreeN.succ b) (fun _ =>
        omegaSectorLevelDrop b (TreeN.succ (Word.depth w)) amplitude) := by
    apply FinSum.sumC_congr
    intro d
    exact omegaSelectedCylinderCurrent_exact b z label hl amplitude (c :: w) d
  rw [hc, LocalStar.sumC_const,
    omegaSelectedCylinderCurrent_exact, omegaSectorLevelDrop_succ]
  change omegaNoteArity b * (inv (omegaNoteArity b) *
    omegaSectorLevelDrop b (Word.depth w) amplitude) = _
  rw [← mul_assoc, LocalStar.mul_inv_self (omegaNoteArity_ne_zero b), one_mul]

end Rootless
end LocalStar
