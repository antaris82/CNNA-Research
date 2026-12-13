import Rootless_Global.G259SelectedWordSector
import Rootless_Global.G255NoteSectorProfiles

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSectorScan (b : TreeN) : Word TreeN → Bool × TreeN
  | [] => (true, TreeN.zero)
  | c :: w =>
      let s := omegaSectorScan b w
      if s.1 = true ∧ TreeN.PathLT c b then
        (true, TreeN.succ s.2)
      else (false, s.2)

def omegaSideSectorPotential (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : QStar) : OmegaNode TreeN.zero → QStar
  | .spine _ => 𝟘
  | .side z' c _ w =>
      if z' = z ∧ c = label then
        omegaNoteSectorProfile b (omegaSectorScan b w).2 amplitude
      else 𝟘

theorem omegaSectorScan_selected (b : TreeN) (w : Word (Child b)) :
    omegaSectorScan b (ArityEmbedding.wordOmega w) = (true, Word.depth w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change (if (omegaSectorScan b (ArityEmbedding.wordOmega w)).1 = true ∧
          TreeN.PathLT c.idx b then
        (true, TreeN.succ (omegaSectorScan b (ArityEmbedding.wordOmega w)).2)
        else (false, (omegaSectorScan b (ArityEmbedding.wordOmega w)).2)) =
        (true, TreeN.succ (Word.depth w))
      rw [ih]
      rw [ite_eq_left ⟨rfl, c.lt⟩]

theorem omegaSectorScan_frozen (b c : TreeN) (w : Word TreeN)
    (h : (omegaSectorScan b w).1 = false) :
    omegaSectorScan b (c :: w) = (false, (omegaSectorScan b w).2) := by
  change (if (omegaSectorScan b w).1 = true ∧ TreeN.PathLT c b then
    (true, TreeN.succ (omegaSectorScan b w).2)
    else (false, (omegaSectorScan b w).2)) = _
  rw [ite_eq_right (fun hc => Bool.noConfusion (h.symm.trans hc.1))]

theorem omegaSectorScan_exit (b c : TreeN) (w : Word TreeN)
    (h : ¬ TreeN.PathLT c b) :
    omegaSectorScan b (c :: w) = (false, (omegaSectorScan b w).2) := by
  change (if (omegaSectorScan b w).1 = true ∧ TreeN.PathLT c b then
    (true, TreeN.succ (omegaSectorScan b w).2)
    else (false, (omegaSectorScan b w).2)) = _
  rw [ite_eq_right (fun hc => h hc.2)]

theorem omegaSideSectorPotential_selected (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word (Child b)) :
    omegaSideSectorPotential b z label amplitude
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
    omegaNoteSectorProfile b (omegaSectorScan b (ArityEmbedding.wordOmega w)).2 amplitude
    else 𝟘) = _
  rw [ite_eq_left ⟨rfl, rfl⟩, omegaSectorScan_selected]

theorem omegaSideSectorPotential_exit_constant (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word TreeN) (c : TreeN) (hc : ¬ TreeN.PathLT c b) :
    omegaSideSectorPotential b z label amplitude (OmegaNode.side z label hl (c :: w)) =
    omegaSideSectorPotential b z label amplitude (OmegaNode.side z label hl w) := by
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan b (c :: w)).2 amplitude else 𝟘) =
    (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan b w).2 amplitude else 𝟘)
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, omegaSectorScan_exit b c w hc]

theorem omegaSideSectorPotential_frozen_constant (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (w : Word TreeN) (c : TreeN) (hw : (omegaSectorScan b w).1 = false) :
    omegaSideSectorPotential b z label amplitude (OmegaNode.side z label hl (c :: w)) =
    omegaSideSectorPotential b z label amplitude (OmegaNode.side z label hl w) := by
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan b (c :: w)).2 amplitude else 𝟘) =
    (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan b w).2 amplitude else 𝟘)
  rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩, omegaSectorScan_frozen b c w hw]


theorem omegaSideSectorPotential_selected_interior (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar)
    (c d : Child b) (w : Word (Child b)) :
    (omegaNoteArity b + 𝟙) *
      omegaSideSectorPotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) =
      omegaSideSectorPotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w) +
      omegaNoteArity b * omegaSideSectorPotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (d :: c :: w)) := by
  rw [omegaSideSectorPotential_selected, omegaSideSectorPotential_selected,
    omegaSideSectorPotential_selected]
  exact omegaNoteSectorProfile_interior b (Word.depth w) amplitude

theorem omegaSideSectorPotential_root (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : QStar) :
    omegaSideSectorPotential b z label amplitude (OmegaNode.side z label hl []) = 𝟘 := by
  have h := omegaSideSectorPotential_selected b z label hl amplitude ([] : Word (Child b))
  change omegaSideSectorPotential b z label amplitude (OmegaNode.side z label hl []) =
    omegaNoteSectorProfile b TreeN.zero amplitude at h
  rw [h, omegaNoteSectorProfile_zero]

end Rootless
end LocalStar
