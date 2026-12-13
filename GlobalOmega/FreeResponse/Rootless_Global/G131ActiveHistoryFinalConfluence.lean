import Rootless_Global.G117IndependentDualNaturality

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaIndependentResponse_terminalSet_congr
    (vs ws : List (OmegaNode TreeN.zero))
    (hsame : ∀ v, InL v vs ↔ InL v ws)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    OmegaFiniteFreeResponse ws g U E := by
  refine ⟨?_, hU.2.1, ?_⟩
  · intro v hv
    exact hU.1 v ((hsame v).mpr hv)
  · intro V M hV hM
    exact hU.2.2 V M
      (fun v hv => hV v ((hsame v).mp hv)) hM

theorem omegaTwoTerminalInsertion_membership
    (vs : List (OmegaNode TreeN.zero))
    (c d v : OmegaNode TreeN.zero) :
    InL v (d :: c :: vs) ↔ InL v (c :: d :: vs) := by
  constructor
  · intro h
    cases h with
    | inl hv => exact Or.inr (Or.inl hv)
    | inr hrest =>
        cases hrest with
        | inl hv => exact Or.inl hv
        | inr hv => exact Or.inr (Or.inr hv)
  · intro h
    cases h with
    | inl hv => exact Or.inr (Or.inl hv)
    | inr hrest =>
        cases hrest with
        | inl hv => exact Or.inl hv
        | inr hv => exact Or.inr (Or.inr hv)

theorem omegaActiveHistory_finalConfluence
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero)
    (g Ucd Udc : OmegaNode TreeN.zero → QStar)
    (Ecd Edc : QStar)
    (hcd : OmegaFiniteFreeResponse (d :: c :: vs) g Ucd Ecd)
    (hdc : OmegaFiniteFreeResponse (c :: d :: vs) g Udc Edc) :
    Ucd = Udc ∧ Ecd = Edc := by
  have hMoved : OmegaFiniteFreeResponse (c :: d :: vs) g Ucd Ecd :=
    omegaIndependentResponse_terminalSet_congr
      (d :: c :: vs) (c :: d :: vs)
      (omegaTwoTerminalInsertion_membership vs c d) g Ucd Ecd hcd
  exact omegaFiniteFreeResponse_unique_independent
    anchor (c :: d :: vs) (Or.inr (Or.inr ha))
    g Ucd Udc Ecd Edc hMoved hdc

theorem omegaActiveHistory_flux_confluence
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (c d : OmegaNode TreeN.zero)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor
      (d :: c :: vs) g h B) :
    OmegaIndependentBoundaryFlux anchor (c :: d :: vs) g h B := by
  have hsub : ∀ v, InL v (d :: c :: vs) → InL v (c :: d :: vs) := by
    intro v hv
    exact (omegaTwoTerminalInsertion_membership vs c d v).mp hv
  obtain ⟨U, E, hU, hFlux⟩ := omegaIndependentFlux_refines
    anchor (d :: c :: vs) (c :: d :: vs) hsub g h B hB
  exact omegaIndependentFlux_source_trace_congr
    anchor (c :: d :: vs) U g h B
    (by
      intro v hv
      exact hU.1 v ((omegaTwoTerminalInsertion_membership vs c d v).mpr hv))
    hFlux

theorem omegaActiveHistory_flux_order_iff
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (c d : OmegaNode TreeN.zero)
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar) :
    OmegaIndependentBoundaryFlux anchor (d :: c :: vs) g h B ↔
      OmegaIndependentBoundaryFlux anchor (c :: d :: vs) g h B := by
  constructor
  · exact omegaActiveHistory_flux_confluence anchor vs c d g h B
  · exact omegaActiveHistory_flux_confluence anchor vs d c g h B

end Rootless
end LocalStar
