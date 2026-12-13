import Rootless_Global.G267SectorCutEnergy
import Rootless_Global.G263BalancedSector
import DimensionFoundation.OmegaFiniteSupport

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaSectorDipole (c : TreeN) : QStar :=
  OmegaModule.deltaN TreeN.zero 𝟙 c + -OmegaModule.deltaN (TreeN.succ TreeN.zero) 𝟙 c

theorem omegaSectorDipole_zero : omegaSectorDipole TreeN.zero = 𝟙 := by
  unfold omegaSectorDipole
  rw [OmegaModule.deltaN_eq 𝟙 rfl,
    OmegaModule.deltaN_ne 𝟙 (fun h => TreeN.succ_ne_zero TreeN.zero h.symm),
    neg_zero, add_zero]

theorem omegaSectorDipole_balanced (b : TreeN) :
    FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => omegaSectorDipole c.idx) = 𝟘 := by
  change FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c =>
    OmegaModule.deltaN TreeN.zero 𝟙 c.idx + -OmegaModule.deltaN (TreeN.succ TreeN.zero) 𝟙 c.idx) = 𝟘
  rw [LocalStar.sumC_sub]
  change OmegaModule.sumUpTo (OmegaModule.deltaN TreeN.zero 𝟙)
      (TreeN.succ (TreeN.succ b)) +
    -OmegaModule.sumUpTo (OmegaModule.deltaN (TreeN.succ TreeN.zero) 𝟙)
      (TreeN.succ (TreeN.succ b)) = 𝟘
  have hx : TreeN.PathLT (TreeN.succ TreeN.zero) (TreeN.succ (TreeN.succ b)) := by
    exact TreeN.PathLT.succ_lt UnitChild.only UnitChild.only (TreeN.zero_lt_succ b)
  have hy := OmegaModule.sumUpTo_deltaN_lt (K := QStar) (𝟙 : QStar) hx
  rw [OmegaModule.sumUpTo_deltaN_lt 𝟙 (TreeN.zero_lt_succ _), hy, add_neg_cancel]

theorem omegaBalancedSidePotential_nontrivial_of_amplitude
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : TreeN → QStar) (c : Child (TreeN.succ (TreeN.succ b)))
    (hc : amplitude c.idx ≠ 𝟘) :
    omegaBalancedSidePotential (TreeN.succ b) z label amplitude
      (omegaStep TreeN.zero (OmegaNode.side z label hl []) c.idx) ≠
    omegaBalancedSidePotential (TreeN.succ b) z label amplitude (OmegaNode.side z label hl []) := by
  rw [omegaBalancedSidePotential_first_child, omegaBalancedSidePotential_root]
  unfold omegaNoteSectorProfile
  have hn : (𝟙 : QStar) + -omegaNoteDecay (TreeN.succ b) (TreeN.succ TreeN.zero) ≠ 𝟘 := by
    rw [omegaNoteDecay_succ, omegaNoteDecay_zero]
    change (𝟙 : QStar) + -(inv (omegaNoteArity (TreeN.succ b)) * 𝟙) ≠ 𝟘
    rw [mul_one]
    exact omegaNoteArity_branching_den_ne_zero b
  exact TField.mul_ne_zero' hc hn

theorem omegaSectorDipole_nontrivial (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) :
    ∃ v w : OmegaNode TreeN.zero,
      omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole v ≠
      omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole w := by
  let c : Child (TreeN.succ (TreeN.succ b)) := Child.zeroC UnitChild.only (TreeN.succ b)
  refine ⟨omegaStep TreeN.zero (OmegaNode.side z label hl []) c.idx, OmegaNode.side z label hl [], ?_⟩
  apply omegaBalancedSidePotential_nontrivial_of_amplitude
  change omegaSectorDipole TreeN.zero ≠ 𝟘
  rw [omegaSectorDipole_zero]
  exact fun h => TField.zero_ne_one h.symm


theorem omegaBalancedSide_spine_step_zero (b : TreeN) (z y : TreeZ) (label k : TreeN)
    (amplitude : TreeN → QStar) :
    omegaBalancedSidePotential b z label amplitude (omegaStep TreeN.zero (OmegaNode.spine y) k) = 𝟘 := by
  by_cases hk : k = TreeN.zero
  · rw [hk]
    change omegaBalancedSidePotential b z label amplitude
      (if h : TreeN.zero = TreeN.zero then OmegaNode.spine (y + TreeZ.oneZ)
        else OmegaNode.side y TreeN.zero h []) = 𝟘
    rw [dite_eq_left rfl]
    rfl
  · change omegaBalancedSidePotential b z label amplitude
      (if h : k = TreeN.zero then OmegaNode.spine (y + TreeZ.oneZ)
        else OmegaNode.side y k h []) = 𝟘
    rw [dite_eq_right hk]
    change (if y = z ∧ k = label then
      omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) []).2
        (amplitude (omegaSectorFirst [])) else 𝟘) = 𝟘
    by_cases h : y = z ∧ k = label
    · rw [ite_eq_left h]
      exact omegaNoteSectorProfile_zero b _
    · rw [ite_eq_right h]

theorem omegaBalancedSide_outside_child (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar) (v : OmegaNode TreeN.zero) (k : TreeN)
    (hk : ¬ TreeN.PathLT k (TreeN.succ b)) :
    omegaBalancedSidePotential b z label amplitude (omegaStep TreeN.zero v k) =
      omegaBalancedSidePotential b z label amplitude v := by
  cases v with
  | spine y =>
      rw [omegaBalancedSide_spine_step_zero]
      rfl
  | side y d hd w =>
      by_cases h : y = z ∧ d = label
      · obtain ⟨hy, hdlabel⟩ := h
        subst y
        subst d
        exact omegaBalancedSidePotential_exit_constant b z label hd amplitude w k hk
      · change (if y = z ∧ d = label then
          omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (k :: w)).2
            (amplitude (omegaSectorFirst (k :: w))) else 𝟘) =
          (if y = z ∧ d = label then
          omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
            (amplitude (omegaSectorFirst w)) else 𝟘)
        rw [ite_eq_right h, ite_eq_right h]


theorem omegaSectorScan_inactive_parent_or_exit (b c : TreeN) (w : Word TreeN)
    (h : (omegaSectorScan b (c :: w)).1 = false) :
    (omegaSectorScan b w).1 = false ∨ ¬ TreeN.PathLT c b := by
  by_cases hc : TreeN.PathLT c b
  · left
    cases hs : (omegaSectorScan b w).1 with
    | false => rfl
    | true =>
      have he : omegaSectorScan b (c :: w) =
          (true, TreeN.succ (omegaSectorScan b w).2) := by
        change (if (omegaSectorScan b w).1 = true ∧ TreeN.PathLT c b then
          (true, TreeN.succ (omegaSectorScan b w).2)
          else (false, (omegaSectorScan b w).2)) = _
        rw [ite_eq_left ⟨hs, hc⟩]
      rw [he] at h
      cases h
  · exact Or.inr hc

theorem omegaBalancedSide_constant_kirchhoff (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar) (v : OmegaNode TreeN.zero)
    (hp : omegaBalancedSidePotential b z label amplitude (omegaParent TreeN.zero v) =
      omegaBalancedSidePotential b z label amplitude v)
    (hc : ∀ k, omegaBalancedSidePotential b z label amplitude (omegaStep TreeN.zero v k) =
      omegaBalancedSidePotential b z label amplitude v) :
    omegaBalancedSidePotential b z label amplitude (omegaParent TreeN.zero v) +
      FinSum.sumC (TreeN.succ b) (fun c =>
        omegaBalancedSidePotential b z label amplitude (omegaStep TreeN.zero v c.idx)) =
    (omegaNoteArity b + 𝟙) * omegaBalancedSidePotential b z label amplitude v := by
  rw [hp, FinSum.sumC_congr (fun c => hc c.idx), LocalStar.sumC_const]
  change omegaBalancedSidePotential b z label amplitude v +
    omegaNoteArity b * omegaBalancedSidePotential b z label amplitude v = _
  rw [right_distrib, one_mul, add_comm]

theorem omegaSelectedWordNode_side_form (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (w : Word (Child b)) :
    omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w =
      OmegaNode.side z label hl (ArityEmbedding.wordOmega w) := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [omegaSelectedWordNode_cons, ih]; rfl


theorem omegaBalancedSide_global_kirchhoff (b : TreeN) (z : TreeZ) (label : TreeN)
    (amplitude : TreeN → QStar)
    (hbal : FinSum.sumC (TreeN.succ b) (fun c => amplitude c.idx) = 𝟘)
    (v : OmegaNode TreeN.zero) :
    (∀ k, ¬ TreeN.PathLT k (TreeN.succ b) →
      omegaBalancedSidePotential b z label amplitude (omegaStep TreeN.zero v k) =
        omegaBalancedSidePotential b z label amplitude v) ∧
    omegaBalancedSidePotential b z label amplitude (omegaParent TreeN.zero v) +
      FinSum.sumC (TreeN.succ b) (fun c =>
        omegaBalancedSidePotential b z label amplitude (omegaStep TreeN.zero v c.idx)) =
      (omegaNoteArity b + 𝟙) * omegaBalancedSidePotential b z label amplitude v := by
  constructor
  · intro k hk
    exact omegaBalancedSide_outside_child b z label amplitude v k hk
  · cases v with
    | spine y =>
      apply omegaBalancedSide_constant_kirchhoff
      · rfl
      · intro k
        exact omegaBalancedSide_spine_step_zero b z y label k amplitude
    | side y d hd w =>
      by_cases hmatch : y = z ∧ d = label
      · obtain ⟨hy, hdl⟩ := hmatch
        subst y
        subst d
        cases hs : (omegaSectorScan (TreeN.succ b) w).1 with
        | false =>
          apply omegaBalancedSide_constant_kirchhoff
          · cases w with
            | nil => cases hs
            | cons k t =>
              change omegaBalancedSidePotential b z label amplitude (OmegaNode.side z label hd t) =
                omegaBalancedSidePotential b z label amplitude (OmegaNode.side z label hd (k :: t))
              cases omegaSectorScan_inactive_parent_or_exit (TreeN.succ b) k t hs with
              | inl hf => exact (omegaBalancedSidePotential_frozen_constant b z label hd amplitude t k hf).symm
              | inr hf => exact (omegaBalancedSidePotential_exit_constant b z label hd amplitude t k hf).symm
          · intro k
            exact omegaBalancedSidePotential_frozen_constant b z label hd amplitude w k hs
        | true =>
          obtain ⟨t, ht⟩ := (omegaSectorScan_active_iff_selected_image (TreeN.succ b) w).mp hs
          cases t with
          | nil =>
            change ([] : Word TreeN) = w at ht
            subst w
            have hr := omegaBalancedSidePotential_root_childsum b z label hd amplitude hbal
            change (𝟘 : QStar) + FinSum.sumC (TreeN.succ b) (fun c =>
              omegaBalancedSidePotential b z label amplitude
                (omegaStep TreeN.zero (OmegaNode.side z label hd []) c.idx)) =
              (omegaNoteArity b + 𝟙) * omegaBalancedSidePotential b z label amplitude
                (OmegaNode.side z label hd [])
            rw [hr, omegaBalancedSidePotential_root, mul_zero, zero_add]
          | cons c t =>
            have hi := omegaBalancedSidePotential_interior_kirchhoff b z label hd amplitude c t
            rw [omegaSelectedWordNode_side_form] at hi
            rw [← ht]
            exact hi
      · apply omegaBalancedSide_constant_kirchhoff
        · cases w with
          | nil =>
            change (𝟘 : QStar) = (if y = z ∧ d = label then
              omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) []).2
                (amplitude (omegaSectorFirst [])) else 𝟘)
            rw [ite_eq_right hmatch]
          | cons c t =>
            change (if y = z ∧ d = label then
              omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) t).2
                (amplitude (omegaSectorFirst t)) else 𝟘) =
              (if y = z ∧ d = label then
              omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (c :: t)).2
                (amplitude (omegaSectorFirst (c :: t))) else 𝟘)
            rw [ite_eq_right hmatch, ite_eq_right hmatch]
        · intro k
          change (if y = z ∧ d = label then
            omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) (k :: w)).2
              (amplitude (omegaSectorFirst (k :: w))) else 𝟘) =
            (if y = z ∧ d = label then
            omegaNoteSectorProfile b (omegaSectorScan (TreeN.succ b) w).2
              (amplitude (omegaSectorFirst w)) else 𝟘)
          rw [ite_eq_right hmatch, ite_eq_right hmatch]


theorem omegaSectorDipole_nonconstant_global_kirchhoff (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) :
    (∃ v w : OmegaNode TreeN.zero,
      omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole v ≠
      omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole w) ∧
    ∀ v : OmegaNode TreeN.zero,
      (∀ k, ¬ TreeN.PathLT k (TreeN.succ (TreeN.succ b)) →
        omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole (omegaStep TreeN.zero v k) =
          omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole v) ∧
      omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole (omegaParent TreeN.zero v) +
        FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c =>
          omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole
            (omegaStep TreeN.zero v c.idx)) =
        (omegaNoteArity (TreeN.succ b) + 𝟙) *
          omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole v := by
  constructor
  · exact omegaSectorDipole_nontrivial b z label hl
  · intro v
    exact omegaBalancedSide_global_kirchhoff (TreeN.succ b) z label omegaSectorDipole
      (omegaSectorDipole_balanced b) v

end Rootless
end LocalStar
