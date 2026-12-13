import Rootless_Global.G323FiniteEdgeTrackedLifting

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem omegaOneEdgeReal_drop_outside (v : OmegaNode TreeN.zero) (c : TreeN)
    (α : TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) (h : e ≠ (v, c)) :
    omegaRealEdgeDrop (omegaOneEdgeReal v c α).potential e = 𝟘 := by
  change omegaRealEdgeDrop (omegaRealScale α
    (fun w => TreeR.ofQ (omegaOneEdgeUnit v c w) +
      -TreeR.ofQ (omegaOneEdgeUnit v c v))) e = 𝟘
  rw [omegaRealEdgeDrop_scale, omegaRealEdgeDrop_shift, omegaRealEdgeDrop_ofQ]
  have hz : omegaEdgeDrop TreeN.zero (omegaOneEdgeUnit v c) e = 𝟘 := by
    apply omegaSiblingFinitePotential_noExterior
    intro hm
    change e = (v, c) ∨ False at hm
    exact h (hm.resolve_right (fun x => x))
  rw [hz, TreeR.ofQ_zero, mul_zero]

def omegaFiniteRealEdgeIntegral (a : OmegaNode TreeN.zero) :
    List (OmegaOrientedEdge TreeN.zero) →
      (OmegaOrientedEdge TreeN.zero → TreeR QStar) → OmegaPinnedRealEnergyCarrier a
  | [], _ => omegaPinnedRealZero a
  | e :: es, f => omegaPinnedRealAdd
      (omegaPinnedRealRebase (omegaOneEdgeReal e.1 e.2 (-f e)) a)
      (omegaFiniteRealEdgeIntegral a es f)

theorem omegaFiniteRealEdgeIntegral_outside (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (f : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) (h : ¬ InL e F) :
    omegaRealEdgeDrop (omegaFiniteRealEdgeIntegral a F f).potential e = 𝟘 := by
  induction F with
  | nil =>
    change (𝟘 : TreeR QStar) + -𝟘 = 𝟘
    rw [neg_zero, add_zero]
  | cons d ds ih =>
    have hd : e ≠ d := fun he => h (Or.inl he)
    have hs : ¬ InL e ds := fun he => h (Or.inr he)
    change omegaRealEdgeDrop (fun v =>
      (omegaPinnedRealRebase (omegaOneEdgeReal d.1 d.2 (-f d)) a).potential v +
      (omegaFiniteRealEdgeIntegral a ds f).potential v) e = 𝟘
    rw [omegaRealEdgeDrop_add, omegaPinnedRealRebase_edgeDrop,
      omegaOneEdgeReal_drop_outside d.1 d.2 (-f d) e (by cases d; exact hd), ih hs,
      add_zero]

theorem omegaFiniteRealEdgeIntegral_on (a : OmegaNode TreeN.zero)
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (f : OmegaOrientedEdge TreeN.zero → TreeR QStar)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    omegaRealEdgeDrop (omegaFiniteRealEdgeIntegral a F f).potential e = f e := by
  induction F with
  | nil => exact False.elim he
  | cons d ds ih =>
    change e = d ∨ InL e ds at he
    change ¬ InL d ds ∧ NodupL ds at hF
    change omegaRealEdgeDrop (fun v =>
      (omegaPinnedRealRebase (omegaOneEdgeReal d.1 d.2 (-f d)) a).potential v +
      (omegaFiniteRealEdgeIntegral a ds f).potential v) e = f e
    rw [omegaRealEdgeDrop_add, omegaPinnedRealRebase_edgeDrop]
    cases he with
    | inl hed =>
      subst e
      rw [omegaFiniteRealEdgeIntegral_outside a ds f d hF.1]
      cases d with
      | mk v c => rw [omegaOneEdgeReal_drop, neg_neg, add_zero]
    | inr hes =>
      have hed : e ≠ d := by
        intro hh
        subst e
        exact hF.1 hes
      rw [omegaOneEdgeReal_drop_outside d.1 d.2 (-f d) e (by cases d; exact hed),
        ih hF.2 hes, zero_add]

end Rootless
end LocalStar
