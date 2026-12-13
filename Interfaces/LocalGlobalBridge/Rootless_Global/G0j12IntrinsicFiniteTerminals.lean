import Rootless_Global.G0j11GlobalFreeChartIndependence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

variable {b : TreeN} {hb : TreeN.PathLT TreeN.zero b}

private theorem omega_collect_exact_addresses (axis : Child b) (z : TreeZ) :
    (vs : List (OmegaNode axis.idx)) →
      (∀ v, InL v vs → ∃ w : Word (Child b),
        omegaNode axis (descend axis (Node.spine z) w) = v) →
      ∃ ws : List (Word (Child b)),
        ∀ v : OmegaNode axis.idx,
          InL v vs ↔ ∃ w, InL w ws ∧
            omegaNode axis (descend axis (Node.spine z) w) = v
  | [], _ => by
      refine ⟨[], ?_⟩
      intro v
      constructor
      · intro h
        exact h.elim
      · intro h
        obtain ⟨w, hw, _⟩ := h
        exact hw.elim
  | v :: vs, haddr => by
      obtain ⟨w, hw⟩ := haddr v (Or.inl rfl)
      obtain ⟨ws, hws⟩ := omega_collect_exact_addresses axis z vs (by
        intro u hu
        exact haddr u (Or.inr hu))
      refine ⟨w :: ws, ?_⟩
      intro u
      constructor
      · intro hu
        cases hu with
        | inl he =>
            rw [he]
            exact ⟨w, Or.inl rfl, hw⟩
        | inr ht =>
            obtain ⟨t, ht', he⟩ := (hws u).mp ht
            exact ⟨t, Or.inr ht', he⟩
      · intro hu
        obtain ⟨t, ht, he⟩ := hu
        cases ht with
        | inl eq =>
            rw [eq, hw] at he
            exact Or.inl he.symm
        | inr ht =>
            exact Or.inr ((hws u).mpr ⟨t, ht, he⟩)

theorem omegaFiniteTerminals_chart_exists
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs) :
    ∃ b : TreeN, ∃ hb : TreeN.PathLT TreeN.zero b,
      ∃ C : OmegaFiniteResponseChart b (zeroAxis hb),
        ∀ v : OmegaNode TreeN.zero,
          InL v vs ↔ ∃ w, InL w C.terminals.list ∧
            omegaChartVertex C w = v := by
  obtain ⟨b, hb, z, hv, _⟩ := omega_finite_anchored_stage vs []
  let axis : Child b := zeroAxis hb
  have haddr : ∀ v : OmegaNode TreeN.zero, InL v vs →
      ∃ w : Word (Child b),
        omegaNode axis (descend axis (Node.spine z) w) = v := by
    intro v h
    obtain ⟨u, hu, hc⟩ := hv v h
    exact omega_anchored_address axis z v ⟨u, hu⟩ hc
  obtain ⟨ws, hws⟩ := omega_collect_exact_addresses axis z vs haddr
  have hneW : ∃ w : Word (Child b), InL w (FTree.dedupL ws) := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨w, hw, _⟩ := (hws v).mp hv
    exact ⟨w, (FTree.mem_dedupL ws w).mpr hw⟩
  let B : Ground.Terminals b :=
    ⟨FTree.dedupL ws, FTree.nodup_dedupL ws, hneW⟩
  let C : OmegaFiniteResponseChart b axis := ⟨z, B⟩
  refine ⟨b, hb, C, ?_⟩
  intro v
  change InL v vs ↔ ∃ w, InL w (FTree.dedupL ws) ∧
    omegaNode axis (descend axis (Node.spine z) w) = v
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := (hws v).mp h
    exact ⟨w, (FTree.mem_dedupL ws w).mpr hw, he⟩
  · intro h
    obtain ⟨w, hw, he⟩ := h
    exact (hws v).mpr ⟨w, (FTree.mem_dedupL ws w).mp hw, he⟩

def OmegaFiniteFreeOptimal
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) : Prop :=
  (∀ v, InL v vs → U v = g v) ∧
    ∃ E : QStar, omegaEnergyBound TreeN.zero U E ∧
      ∀ V : OmegaNode TreeN.zero → QStar, ∀ M : QStar,
        (∀ v, InL v vs → V v = g v) →
        omegaEnergyBound TreeN.zero V M → E ≤ M

theorem omegaFiniteTerminals_trace_iff
    (vs : List (OmegaNode TreeN.zero))
    (C : OmegaFiniteResponseChart b (zeroAxis hb))
    (hcover : ∀ v : OmegaNode TreeN.zero,
      InL v vs ↔ ∃ w, InL w C.terminals.list ∧ omegaChartVertex C w = v)
    (g U : OmegaNode TreeN.zero → QStar) :
    (∀ v, InL v vs → U v = g v) ↔
    (∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = g (omegaChartVertex C w)) := by
  constructor
  · intro h w hw
    apply h
    exact (hcover _).mpr ⟨w, hw, rfl⟩
  · intro h v hv
    obtain ⟨w, hw, he⟩ := (hcover v).mp hv
    rw [← he]
    exact h w hw

theorem omegaFiniteFreeOptimal_unique
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U V : OmegaNode TreeN.zero → QStar)
    (hU : OmegaFiniteFreeOptimal vs g U)
    (hV : OmegaFiniteFreeOptimal vs g V) : U = V := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  let E := omegaChartFreeEnergy C f
  have hTraceU : ∀ w, InL w C.terminals.list →
      U (omegaChartVertex C w) = f w :=
    (omegaFiniteTerminals_trace_iff vs C hcover g U).mp hU.1
  have hTraceV : ∀ w, InL w C.terminals.list →
      V (omegaChartVertex C w) = f w :=
    (omegaFiniteTerminals_trace_iff vs C hcover g V).mp hV.1
  have hCanonTrace : ∀ v, InL v vs →
      omegaChartFreePotential C f v = g v :=
    (omegaFiniteTerminals_trace_iff vs C hcover g
      (omegaChartFreePotential C f)).mpr (omegaChartFreePotential_trace C f)
  obtain ⟨EU, hUBound, hUmin⟩ := hU.2
  obtain ⟨EV, hVBound, hVmin⟩ := hV.2
  have hE_le_EU : E ≤ EU :=
    omegaChartFreeEnergy_le_bound C f U EU hTraceU hUBound
  have hEU_le_E : EU ≤ E :=
    hUmin (omegaChartFreePotential C f) E hCanonTrace
      (omegaChartFreePotential_energyBound C f)
  have hE_le_EV : E ≤ EV :=
    omegaChartFreeEnergy_le_bound C f V EV hTraceV hVBound
  have hEV_le_E : EV ≤ E :=
    hVmin (omegaChartFreePotential C f) E hCanonTrace
      (omegaChartFreePotential_energyBound C f)
  have hEUeq : EU = E := TOField.le_antisymm hEU_le_E hE_le_EU
  have hEVeq : EV = E := TOField.le_antisymm hEV_le_E hE_le_EV
  have hUBoundE : omegaEnergyBound TreeN.zero U E := by
    rw [← hEUeq]
    exact hUBound
  have hVBoundE : omegaEnergyBound TreeN.zero V E := by
    rw [← hEVeq]
    exact hVBound
  funext v
  exact omegaChartHull_optimal_unique_zero C f U V
    hTraceU hUBoundE hTraceV hVBoundE v

theorem omegaFiniteFreeOptimal_exists_unique
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      OmegaFiniteFreeOptimal vs g U ∧
        ∀ V : OmegaNode TreeN.zero → QStar,
          OmegaFiniteFreeOptimal vs g V → V = U := by
  obtain ⟨b, hb, C, hcover⟩ := omegaFiniteTerminals_chart_exists vs hne
  let f : Word (Child b) → QStar := fun w => g (omegaChartVertex C w)
  let U := omegaChartFreePotential C f
  let E := omegaChartFreeEnergy C f
  have htrace : ∀ v, InL v vs → U v = g v :=
    (omegaFiniteTerminals_trace_iff vs C hcover g U).mpr
      (omegaChartFreePotential_trace C f)
  have hmin : ∀ V : OmegaNode TreeN.zero → QStar, ∀ M : QStar,
      (∀ v, InL v vs → V v = g v) →
      omegaEnergyBound TreeN.zero V M → E ≤ M := by
    intro V M hv hb
    exact omegaChartFreeEnergy_le_bound C f V M
      ((omegaFiniteTerminals_trace_iff vs C hcover g V).mp hv) hb
  have hopt : OmegaFiniteFreeOptimal vs g U :=
    ⟨htrace, E, omegaChartFreePotential_energyBound C f, hmin⟩
  refine ⟨U, hopt, ?_⟩
  intro V hV
  exact omegaFiniteFreeOptimal_unique vs hne g V U hV hopt

end Rootless
end LocalStar
