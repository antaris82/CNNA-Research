import Rootless_Global.G132ActiveHistoryNoFinalOrientation
import Rootless_Global.G173ExecutableFiniteDtN

open ListOps

namespace LocalStar
namespace Rootless

theorem omegaCurrentValue_terminalSet_congr
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (hsame : ∀ v, InL v vs ↔ InL v ws)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue anchor vs ha g h =
      omegaIndependentBoundaryCurrentValue anchor ws ((hsame anchor).mp ha) g h := by
  let B := omegaIndependentBoundaryCurrentValue anchor vs ha g h
  have hB : OmegaIndependentBoundaryFlux anchor vs g h B :=
    omegaIndependentBoundaryCurrentValue_correct anchor vs ha g h
  have hsub : ∀ v, InL v vs → InL v ws := fun v hv => (hsame v).mp hv
  obtain ⟨U, E, hU, hF⟩ := omegaIndependentFlux_refines anchor vs ws hsub g h B hB
  have hFw : OmegaIndependentBoundaryFlux anchor ws g h B :=
    omegaIndependentFlux_source_trace_congr anchor ws U g h B
      (by intro v hv; exact hU.1 v ((hsame v).mpr hv)) hF
  exact (omegaIndependentBoundaryCurrentValue_unique anchor ws ((hsame anchor).mp ha)
    g h B hFw).symm

theorem omegaFiniteDtNMatrix_terminalSet_congr
    (anchor : OmegaNode TreeN.zero)
    (vs ws : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (hsame : ∀ v, InL v vs ↔ InL v ws) :
    omegaFiniteDtNMatrix anchor vs ha =
      omegaFiniteDtNMatrix anchor ws ((hsame anchor).mp ha) := by
  funext x y
  exact omegaCurrentValue_terminalSet_congr anchor vs ws ha hsame
    (omegaTerminalImpulse x) (omegaTerminalImpulse y)

theorem omegaActiveHistory_currentValue_order
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue anchor (d :: c :: vs)
        (Or.inr (Or.inr ha)) g h =
      omegaIndependentBoundaryCurrentValue anchor (c :: d :: vs)
        (Or.inr (Or.inr ha)) g h := by
  apply (omegaIndependentBoundaryCurrentValue_unique anchor (c :: d :: vs)
    (Or.inr (Or.inr ha)) g h _ ?_).symm
  exact (omegaActiveHistory_flux_order_iff anchor vs c d g h _).mp
    (omegaIndependentBoundaryCurrentValue_correct anchor (d :: c :: vs)
      (Or.inr (Or.inr ha)) g h)

theorem omegaActiveHistory_DtN_order
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero) :
    omegaFiniteDtNMatrix anchor (d :: c :: vs) (Or.inr (Or.inr ha)) =
      omegaFiniteDtNMatrix anchor (c :: d :: vs) (Or.inr (Or.inr ha)) := by
  funext x y
  exact omegaActiveHistory_currentValue_order anchor vs ha c d
    (omegaTerminalImpulse x) (omegaTerminalImpulse y)

theorem omegaActiveHistory_not_DtN_histJ_factor
    {b : TreeN} {i j : Child b} (hij : i ≠ j)
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero) :
    ¬ ∃ read : (OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar) → COp b,
      read (omegaFiniteDtNMatrix anchor (d :: c :: vs) (Or.inr (Or.inr ha))) = histJ i j ∧
      read (omegaFiniteDtNMatrix anchor (c :: d :: vs) (Or.inr (Or.inr ha))) = histJ j i := by
  intro h
  obtain ⟨read, h1, h2⟩ := h
  have he : histJ j i = histJ i j := by
    calc
      histJ j i = read (omegaFiniteDtNMatrix anchor (c :: d :: vs) (Or.inr (Or.inr ha))) := h2.symm
      _ = read (omegaFiniteDtNMatrix anchor (d :: c :: vs) (Or.inr (Or.inr ha))) :=
        congrArg read (omegaActiveHistory_DtN_order anchor vs ha c d).symm
      _ = histJ i j := h1
  exact histJ_ne hij he

theorem omegaActiveHistory_not_response_energy_DtN_histJ_factor
    {b : TreeN} {i j : Child b} (hij : i ≠ j)
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (c d : OmegaNode TreeN.zero)
    (g Ucd Udc : OmegaNode TreeN.zero → QStar)
    (Ecd Edc : QStar)
    (hcd : OmegaFiniteFreeResponse (d :: c :: vs) g Ucd Ecd)
    (hdc : OmegaFiniteFreeResponse (c :: d :: vs) g Udc Edc) :
    ¬ ∃ read : (OmegaNode TreeN.zero → QStar) → QStar →
        (OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar) → COp b,
      read Ucd Ecd
        (omegaFiniteDtNMatrix anchor (d :: c :: vs) (Or.inr (Or.inr ha))) = histJ i j ∧
      read Udc Edc
        (omegaFiniteDtNMatrix anchor (c :: d :: vs) (Or.inr (Or.inr ha))) = histJ j i := by
  intro h
  obtain ⟨read, h1, h2⟩ := h
  obtain ⟨hu, he⟩ := omegaActiveHistory_finalConfluence anchor vs ha c d
    g Ucd Udc Ecd Edc hcd hdc
  rw [hu, he, omegaActiveHistory_DtN_order anchor vs ha c d] at h1
  exact histJ_ne hij (h2.symm.trans h1)

end Rootless
end LocalStar
