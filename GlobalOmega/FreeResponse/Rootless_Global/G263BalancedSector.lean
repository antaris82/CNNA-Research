import Rootless_Global.G262MatchedSideSector

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSectorFirst : Word TreeN → TreeN
  | [] => TreeN.zero
  | c :: w => match w with
    | [] => c
    | _ :: _ => omegaSectorFirst w

def omegaBalancedSidePotential (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar) : OmegaNode TreeN.zero → QStar
  | .spine _ => 𝟘
  | .side z' c _ w =>
      if z' = z ∧ c = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
          (amplitude (omegaSectorFirst w))
      else 𝟘

theorem omegaBalancedSidePotential_root (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar) :
    omegaBalancedSidePotential b z label amplitude (OmegaNode.side z label hl []) = 𝟘 := by
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b TreeN.zero (amplitude TreeN.zero) else 𝟘) = 𝟘
  rw [ite_eq_left ⟨rfl, rfl⟩, omegaNoteSectorProfile_zero]

theorem omegaBalancedSidePotential_first_child (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (c : Child (TreeN.succ b)) :
    omegaBalancedSidePotential b z label amplitude
      (omegaStep TreeN.zero (OmegaNode.side z label hl []) c.idx) =
      omegaNoteSectorProfile b (TreeN.succ TreeN.zero) (amplitude c.idx) := by
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) [c.idx]).2
      (amplitude (omegaSectorFirst [c.idx])) else 𝟘) = _
  rw [ite_eq_left ⟨rfl, rfl⟩]
  have hs := omegaSectorScan_selected (TreeN.succ b) [c]
  change omegaSectorScan (TreeN.succ b) [c.idx] = (true, TreeN.succ TreeN.zero) at hs
  rw [hs]
  rfl

theorem omegaBalancedSidePotential_root_childsum
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘) :
    FinSum.sumC (TreeN.succ b) (fun c =>
      omegaBalancedSidePotential b z label amplitude
        (omegaStep TreeN.zero (OmegaNode.side z label hl []) c.idx)) = 𝟘 := by
  have he : FinSum.sumC (TreeN.succ b) (fun c =>
      omegaBalancedSidePotential b z label amplitude
        (omegaStep TreeN.zero (OmegaNode.side z label hl []) c.idx)) =
      FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx *
        (𝟙 + -omegaNoteDecay b (TreeN.succ TreeN.zero))) := by
    apply FinSum.sumC_congr
    intro c
    rw [omegaBalancedSidePotential_first_child]
    rfl
  rw [he, LocalStar.sumC_mul_right, hbal, zero_mul]

theorem omegaBalancedSidePotential_root_omitted (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (c : TreeN) (hc : ¬ TreeN.PathLT c (TreeN.succ b)) :
    omegaBalancedSidePotential b z label amplitude
      (omegaStep TreeN.zero (OmegaNode.side z label hl []) c) = 𝟘 := by
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) [c]).2
      (amplitude (omegaSectorFirst [c])) else 𝟘) = 𝟘
  rw [ite_eq_left ⟨rfl, rfl⟩, omegaSectorScan_exit (TreeN.succ b) c [] hc]
  exact omegaNoteSectorProfile_zero b (amplitude c)


theorem omegaBalancedSidePotential_selected (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (w : Word (Child (TreeN.succ b))) :
    omegaBalancedSidePotential b z label amplitude
      (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w) =
      omegaNoteSectorProfile b (Word.depth w)
        (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega w))) := by
  have hn : omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w =
      OmegaNode.side z label hl (ArityEmbedding.wordOmega w) := by
    induction w with
    | nil => rfl
    | cons c w ih =>
        rw [omegaSelectedWordNode_cons, ih]
        rfl
  rw [hn]
  change (if z = z ∧ label = label then
    omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (ArityEmbedding.wordOmega w)).2
      (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega w))) else 𝟘) = _
  rw [ite_eq_left ⟨rfl, rfl⟩, omegaSectorScan_selected]

theorem omegaBalancedSidePotential_interior (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (c d e : Child (TreeN.succ b)) (w : Word (Child (TreeN.succ b))) :
    (omegaNoteArity b + 𝟙) *
      omegaBalancedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (d :: c :: w)) =
      omegaBalancedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) +
      omegaNoteArity b * omegaBalancedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (e :: d :: c :: w)) := by
  rw [omegaBalancedSidePotential_selected, omegaBalancedSidePotential_selected,
    omegaBalancedSidePotential_selected]
  change (omegaNoteArity b + 𝟙) *
      omegaNoteSectorProfile b (TreeN.succ (TreeN.succ (Word.depth w)))
        (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w)))) =
      omegaNoteSectorProfile b (TreeN.succ (Word.depth w))
        (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w)))) +
      omegaNoteArity b * omegaNoteSectorProfile b (TreeN.succ (TreeN.succ (TreeN.succ (Word.depth w))))
        (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))))
  exact omegaNoteSectorProfile_interior b (TreeN.succ (Word.depth w)) _


theorem omegaBalancedSidePotential_first_interior (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (c d : Child (TreeN.succ b)) :
    (omegaNoteArity b + 𝟙) *
      omegaBalancedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) [c]) =
      omegaBalancedSidePotential b z label amplitude (OmegaNode.side z label hl []) +
      omegaNoteArity b * omegaBalancedSidePotential b z label amplitude
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) [d, c]) := by
  rw [omegaBalancedSidePotential_selected, omegaBalancedSidePotential_selected,
    omegaBalancedSidePotential_root, zero_add]
  have h := omegaNoteSectorProfile_interior b TreeN.zero (amplitude c.idx)
  rw [omegaNoteSectorProfile_zero, zero_add] at h
  exact h


theorem omegaBalancedSidePotential_frozen_constant (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (w : Word TreeN) (c : TreeN) (hw : (omegaSectorScan (TreeN.succ b) w).1 = false) :
    omegaBalancedSidePotential b z label amplitude (OmegaNode.side z label hl (c :: w)) =
    omegaBalancedSidePotential b z label amplitude (OmegaNode.side z label hl w) := by
  cases w with
  | nil => cases hw
  | cons d t =>
      change (if z = z ∧ label = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (c :: d :: t)).2
          (amplitude (omegaSectorFirst (c :: d :: t))) else 𝟘) =
        (if z = z ∧ label = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (d :: t)).2
          (amplitude (omegaSectorFirst (d :: t))) else 𝟘)
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩,
        omegaSectorScan_frozen (TreeN.succ b) c (d :: t) hw]
      rfl

theorem omegaBalancedSidePotential_exit_constant (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (w : Word TreeN) (c : TreeN) (hc : ¬ TreeN.PathLT c (TreeN.succ b)) :
    omegaBalancedSidePotential b z label amplitude (OmegaNode.side z label hl (c :: w)) =
    omegaBalancedSidePotential b z label amplitude (OmegaNode.side z label hl w) := by
  cases w with
  | nil =>
      change omegaBalancedSidePotential b z label amplitude
        (omegaStep TreeN.zero (OmegaNode.side z label hl []) c) = _
      rw [omegaBalancedSidePotential_root_omitted b z label hl amplitude c hc,
        omegaBalancedSidePotential_root]
  | cons d t =>
      change (if z = z ∧ label = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (c :: d :: t)).2
          (amplitude (omegaSectorFirst (c :: d :: t))) else 𝟘) =
        (if z = z ∧ label = label then
        omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (d :: t)).2
          (amplitude (omegaSectorFirst (d :: t))) else 𝟘)
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩,
        omegaSectorScan_exit (TreeN.succ b) c (d :: t) hc]
      rfl


theorem omegaBalancedSidePotential_children_sum (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (c : Child (TreeN.succ b)) (w : Word (Child (TreeN.succ b))) :
    FinSum.sumC (TreeN.succ b) (fun d =>
      omegaBalancedSidePotential b z label amplitude
        (omegaStep TreeN.zero
          (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) d.idx)) =
    omegaNoteArity b * omegaNoteSectorProfile b (TreeN.succ (TreeN.succ (Word.depth w)))
      (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w)))) := by
  have he : FinSum.sumC (TreeN.succ b) (fun d =>
      omegaBalancedSidePotential b z label amplitude
        (omegaStep TreeN.zero
          (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) d.idx)) =
      FinSum.sumC (TreeN.succ b) (fun _ =>
        omegaNoteSectorProfile b (TreeN.succ (TreeN.succ (Word.depth w)))
          (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (c :: w))))) := by
    apply FinSum.sumC_congr
    intro d
    rw [← omegaSelectedWordNode_cons, omegaBalancedSidePotential_selected]
    rfl
  rw [he, LocalStar.sumC_const]
  rfl

theorem omegaBalancedSidePotential_interior_kirchhoff (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (amplitude : TreeN → QStar)
    (c : Child (TreeN.succ b)) (w : Word (Child (TreeN.succ b))) :
    omegaBalancedSidePotential b z label amplitude
      (omegaParent TreeN.zero
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w))) +
    FinSum.sumC (TreeN.succ b) (fun d =>
      omegaBalancedSidePotential b z label amplitude
        (omegaStep TreeN.zero
          (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) d.idx)) =
    (omegaNoteArity b + 𝟙) * omegaBalancedSidePotential b z label amplitude
      (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) (c :: w)) := by
  rw [omegaSelectedWordNode_cons, omegaParent_step, ← omegaSelectedWordNode_cons]
  rw [omegaBalancedSidePotential_children_sum, omegaBalancedSidePotential_selected,
    omegaBalancedSidePotential_selected]
  cases w with
  | nil =>
      change omegaNoteSectorProfile b TreeN.zero (amplitude TreeN.zero) +
        omegaNoteArity b * omegaNoteSectorProfile b (TreeN.succ (TreeN.succ TreeN.zero)) (amplitude c.idx) =
        (omegaNoteArity b + 𝟙) * omegaNoteSectorProfile b (TreeN.succ TreeN.zero) (amplitude c.idx)
      rw [omegaNoteSectorProfile_zero, zero_add]
      have h := omegaNoteSectorProfile_interior b TreeN.zero (amplitude c.idx)
      rw [omegaNoteSectorProfile_zero, zero_add] at h
      exact h.symm
  | cons d t =>
      exact (omegaNoteSectorProfile_interior b (TreeN.succ (Word.depth t))
        (amplitude (omegaSectorFirst (ArityEmbedding.wordOmega (d :: t))))).symm

end Rootless
end LocalStar
