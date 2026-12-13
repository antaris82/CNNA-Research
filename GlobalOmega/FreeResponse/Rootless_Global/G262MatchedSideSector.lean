import Rootless_Global.G261SideSectorExtension
import Foundation.Algebra

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaMatchedSidePotential (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : QStar) : OmegaNode TreeN.zero → QStar
  | .spine _ => 𝟘
  | .side z' c _ w =>
      if z' = z ∧ c = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2 amplitude
      else 𝟘

theorem omegaMatchedSidePotential_selected (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word (Child (TreeN.succ b))) :
    omegaMatchedSidePotential b z label amplitude
      (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w) =
      omegaNoteSectorProfile b (Word.depth w) amplitude := by
  have hn : omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w =
      OmegaNode.side z label hl (ArityEmbedding.wordOmega w) := by
    induction w with
    | nil => rfl
    | cons c w ih =>
        rw [omegaSelectedWordNode_cons, ih]
        rfl
  rw [hn]
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (ArityEmbedding.wordOmega w)).2 amplitude
    else 𝟘) = _
  rw [ite_eq_left ⟨rfl, rfl⟩, omegaSectorScan_selected]

theorem omegaMatchedSidePotential_exit_constant (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word TreeN) (c : TreeN) (hc : ¬ TreeN.PathLT c (TreeN.succ b)) :
    omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl (c :: w)) =
    omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl w) := by
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (c :: w)).2 amplitude else 𝟘) =
    (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2 amplitude else 𝟘)
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, omegaSectorScan_exit (TreeN.succ b) c w hc]

theorem omegaMatchedSidePotential_frozen_constant (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word TreeN) (c : TreeN) (hw : (omegaSectorScan (TreeN.succ b) w).1 = false) :
    omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl (c :: w)) =
    omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl w) := by
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (c :: w)).2 amplitude else 𝟘) =
    (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2 amplitude else 𝟘)
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, omegaSectorScan_frozen (TreeN.succ b) c w hw]


theorem omegaMatchedSidePotential_selected_interior (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (c d : Child (TreeN.succ b)) (w : Word (Child (TreeN.succ b))) :
    (omegaNoteArity b + 𝟙) *
      omegaMatchedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) =
      omegaMatchedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w) +
      omegaNoteArity b * omegaMatchedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (d :: c :: w)) := by
  rw [omegaMatchedSidePotential_selected, omegaMatchedSidePotential_selected,
    omegaMatchedSidePotential_selected]
  exact omegaNoteSectorProfile_interior b (Word.depth w) amplitude

theorem omegaMatchedSidePotential_root (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar) :
    omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl []) = 𝟘 := by
  have h := omegaMatchedSidePotential_selected b z label hl amplitude ([] : Word (Child (TreeN.succ b)))
  change omegaMatchedSidePotential b z label amplitude (OmegaNode.side z label hl []) =
    omegaNoteSectorProfile b TreeN.zero amplitude at h
  rw [h, omegaNoteSectorProfile_zero]


theorem omegaMatchedSidePotential_children_sum
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (w : Word (Child (TreeN.succ b))) :
    FinSum.sumC (TreeN.succ b) (fun d =>
      omegaMatchedSidePotential b z label amplitude
        (omegaStep TreeN.zero
          (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w) d.idx)) =
      omegaNoteArity b * omegaNoteSectorProfile b (TreeN.succ (Word.depth w)) amplitude := by
  have he : FinSum.sumC (TreeN.succ b) (fun d =>
      omegaMatchedSidePotential b z label amplitude
        (omegaStep TreeN.zero
          (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w) d.idx)) =
      FinSum.sumC (TreeN.succ b) (fun _ =>
        omegaNoteSectorProfile b (TreeN.succ (Word.depth w)) amplitude) := by
    apply FinSum.sumC_congr
    intro d
    rw [← omegaSelectedWordNode_cons]
    exact omegaMatchedSidePotential_selected b z label hl amplitude (d :: w)
  rw [he, LocalStar.sumC_const]
  rfl

theorem omegaMatchedSidePotential_interior_kirchhoff
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (c : Child (TreeN.succ b))
    (w : Word (Child (TreeN.succ b))) :
    omegaMatchedSidePotential b z label amplitude
      (omegaParent TreeN.zero
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w))) +
    FinSum.sumC (TreeN.succ b) (fun d =>
      omegaMatchedSidePotential b z label amplitude
        (omegaStep TreeN.zero
          (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) d.idx)) =
    (omegaNoteArity b + 𝟙) * omegaMatchedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) := by
  rw [omegaSelectedWordNode_cons, omegaParent_step]
  rw [← omegaSelectedWordNode_cons]
  rw [omegaMatchedSidePotential_children_sum, omegaMatchedSidePotential_selected,
    omegaMatchedSidePotential_selected]
  exact (omegaNoteSectorProfile_interior b (Word.depth w) amplitude).symm

end Rootless
end LocalStar
