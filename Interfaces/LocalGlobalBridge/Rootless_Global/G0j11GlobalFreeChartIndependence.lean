import Rootless_Global.G0j10GlobalFreeExistence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b d : TreeN}
variable {hb : TreeN.PathLT TreeN.zero b} {hd : TreeN.PathLT TreeN.zero d}

structure OmegaTerminalDataAgreement
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (f : Word (Child b) → QStar)
    (g : Word (Child d) → QStar) : Prop where
  forward : ∀ w, InL w C.terminals.list →
    ∃ z, InL z D.terminals.list ∧
      omegaChartVertex C w = omegaChartVertex D z ∧ f w = g z
  backward : ∀ z, InL z D.terminals.list →
    ∃ w, InL w C.terminals.list ∧
      omegaChartVertex D z = omegaChartVertex C w ∧ g z = f w

theorem omegaTerminalDataAgreement_symm
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (f : Word (Child b) → QStar)
    (g : Word (Child d) → QStar)
    (h : OmegaTerminalDataAgreement C D f g) :
    OmegaTerminalDataAgreement D C g f :=
  ⟨h.backward, h.forward⟩

theorem omegaTerminalDataAgreement_trace_left
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (f : Word (Child b) → QStar)
    (g : Word (Child d) → QStar)
    (h : OmegaTerminalDataAgreement C D f g)
    (U : OmegaNode TreeN.zero → QStar)
    (hTraceD : ∀ z, InL z D.terminals.list →
      U (omegaChartVertex D z) = g z) :
    ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w := by
  intro w hw
  obtain ⟨z, hz, hv, hf⟩ := h.forward w hw
  calc
    U (omegaChartVertex C w) = U (omegaChartVertex D z) := congrArg U hv
    _ = g z := hTraceD z hz
    _ = f w := hf.symm

theorem omegaTerminalDataAgreement_trace_right
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (f : Word (Child b) → QStar)
    (g : Word (Child d) → QStar)
    (h : OmegaTerminalDataAgreement C D f g)
    (U : OmegaNode TreeN.zero → QStar)
    (hTraceC : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w) :
    ∀ z, InL z D.terminals.list →
      U (omegaChartVertex D z) = g z :=
  omegaTerminalDataAgreement_trace_left D C g f
    (omegaTerminalDataAgreement_symm C D f g h) U hTraceC

def omegaChartFreeEnergy
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar) : QStar :=
  FTree.energyT (FTree.hull C.terminals)
    (FTree.harm (FTree.hull C.terminals) C.terminals.memB f)

def omegaChartFreePotential
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar) : OmegaNode TreeN.zero → QStar :=
  (omegaChartCutCertificate C f).global

theorem omegaChartFreePotential_trace
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar) :
    ∀ w, InL w C.terminals.list →
      omegaChartFreePotential C f (omegaChartVertex C w) = f w :=
  omegaChartOuterCertificate_terminal_values C (FTree.hull C.terminals) f
    (omegaChartCutCertificate C f)

theorem omegaChartFreePotential_energyBound
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar) :
    omegaEnergyBound TreeN.zero (omegaChartFreePotential C f)
      (omegaChartFreeEnergy C f) :=
  omegaChartOuterCertificate_energyBound C (FTree.hull C.terminals) f
    (omegaChartCutCertificate C f)

theorem omegaChartFreeEnergy_le_bound
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (f : Word (Child b) → QStar)
    (V : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hTrace : ∀ w, InL w C.terminals.list →
      V (omegaChartVertex C w) = f w)
    (hBound : omegaEnergyBound TreeN.zero V M) :
    omegaChartFreeEnergy C f ≤ M :=
  (omegaChartCutCertificate_global_minimal C f V M hTrace hBound).2

theorem omegaChartFreeEnergy_eq_of_agreement
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (f : Word (Child b) → QStar)
    (g : Word (Child d) → QStar)
    (h : OmegaTerminalDataAgreement C D f g) :
    omegaChartFreeEnergy C f = omegaChartFreeEnergy D g := by
  have hCD : omegaChartFreeEnergy C f ≤ omegaChartFreeEnergy D g :=
    omegaChartFreeEnergy_le_bound C f
      (omegaChartFreePotential D g) (omegaChartFreeEnergy D g)
      (omegaTerminalDataAgreement_trace_left C D f g h
        (omegaChartFreePotential D g) (omegaChartFreePotential_trace D g))
      (omegaChartFreePotential_energyBound D g)
  have hDC : omegaChartFreeEnergy D g ≤ omegaChartFreeEnergy C f :=
    omegaChartFreeEnergy_le_bound D g
      (omegaChartFreePotential C f) (omegaChartFreeEnergy C f)
      (omegaTerminalDataAgreement_trace_right C D f g h
        (omegaChartFreePotential C f) (omegaChartFreePotential_trace C f))
      (omegaChartFreePotential_energyBound C f)
  exact TOField.le_antisymm hCD hDC

theorem omegaChartFreePotential_eq_of_agreement
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (f : Word (Child b) → QStar)
    (g : Word (Child d) → QStar)
    (h : OmegaTerminalDataAgreement C D f g) :
    omegaChartFreePotential C f = omegaChartFreePotential D g := by
  have he : omegaChartFreeEnergy C f = omegaChartFreeEnergy D g :=
    omegaChartFreeEnergy_eq_of_agreement C D f g h
  have hBoundD : omegaEnergyBound TreeN.zero
      (omegaChartFreePotential D g) (omegaChartFreeEnergy C f) := by
    rw [he]
    exact omegaChartFreePotential_energyBound D g
  have hTraceD : ∀ w, InL w C.terminals.list →
      omegaChartFreePotential D g (omegaChartVertex C w) = f w :=
    omegaTerminalDataAgreement_trace_left C D f g h
      (omegaChartFreePotential D g) (omegaChartFreePotential_trace D g)
  funext v
  exact omegaChartHull_optimal_unique_zero C f
    (omegaChartFreePotential C f) (omegaChartFreePotential D g)
    (omegaChartFreePotential_trace C f)
    (omegaChartFreePotential_energyBound C f)
    hTraceD hBoundD v

theorem omegaChartFreeAnyOptima_eq_of_agreement
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (D : OmegaFiniteResponseChart d (zeroAxis hd))
    (f : Word (Child b) → QStar)
    (g : Word (Child d) → QStar)
    (h : OmegaTerminalDataAgreement C D f g)
    (U V : OmegaNode TreeN.zero → QStar)
    (hTraceU : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w)
    (hBoundU : omegaEnergyBound TreeN.zero U (omegaChartFreeEnergy C f))
    (hTraceV : ∀ z, InL z D.terminals.list →
      V (omegaChartVertex D z) = g z)
    (hBoundV : omegaEnergyBound TreeN.zero V (omegaChartFreeEnergy D g)) :
    U = V := by
  have he : omegaChartFreeEnergy C f = omegaChartFreeEnergy D g :=
    omegaChartFreeEnergy_eq_of_agreement C D f g h
  have hBoundVC : omegaEnergyBound TreeN.zero V (omegaChartFreeEnergy C f) := by
    rw [he]
    exact hBoundV
  have hTraceVC : ∀ w, InL w C.terminals.list →
      V (omegaChartVertex C w) = f w :=
    omegaTerminalDataAgreement_trace_left C D f g h V hTraceV
  funext v
  exact omegaChartHull_optimal_unique_zero C f U V
    hTraceU hBoundU hTraceVC hBoundVC v

end Rootless
end LocalStar
