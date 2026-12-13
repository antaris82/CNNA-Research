import Rootless_Global.G0j24ExteriorEnergyVisibility

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaNestedPinnedFreeResponse_of_harmonicTrace
    (vs ws : List (OmegaNode TreeN.zero))
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (htrace : ∀ v, InL v ws → h v = U v) :
    OmegaFiniteFreeResponse ws h U E := by
  have href : OmegaFiniteFreeResponse ws U U E :=
    omegaFiniteFreeResponse_refines_trace vs ws hsubset g U E hU
  refine ⟨?_, href.2.1, ?_⟩
  · intro v hv
    exact (htrace v hv).symm
  · intro V M hV hBound
    apply href.2.2 V M
    · intro v hv
      exact (hV v hv).trans (htrace v hv)
    · exact hBound

theorem omegaNestedPinnedFreeEnergy_eq_of_harmonicTrace
    (vs ws : List (OmegaNode TreeN.zero))
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F)
    (htrace : ∀ v, InL v ws → h v = U v) :
    E = F := by
  have hU' : OmegaFiniteFreeResponse ws h U E :=
    omegaNestedPinnedFreeResponse_of_harmonicTrace vs ws hsubset
      g h U E hU htrace
  exact omegaFiniteFreeResponse_unique_energy ws h U V E F hU' hV

theorem omegaNestedPinnedFreeEnergy_eq_iff_harmonicTrace
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → h v = g v)
    (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F) :
    E = F ↔ ∀ v, InL v ws → h v = U v := by
  constructor
  · intro he v hv
    have hVU : V = U :=
      omegaFiniteFreeResponse_nested_rigidity vs ws hne hsubset
        g h U V hagree E F hU hV he.symm
    calc
      h v = V v := (hV.1 v hv).symm
      _ = U v := congrFun hVU v
  · intro htrace
    exact omegaNestedPinnedFreeEnergy_eq_of_harmonicTrace vs ws
      hsubset g h U V E F hU hV htrace

theorem omegaNestedPinnedFreeResponse_eq_iff_harmonicTrace
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F) :
    V = U ↔ ∀ v, InL v ws → h v = U v := by
  constructor
  · intro he v hv
    calc
      h v = V v := (hV.1 v hv).symm
      _ = U v := congrFun he v
  · intro htrace
    have hneW : ∃ v, InL v ws := by
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, hsubset v hv⟩
    have hU' : OmegaFiniteFreeResponse ws h U E :=
      omegaNestedPinnedFreeResponse_of_harmonicTrace vs ws hsubset
        g h U E hU htrace
    exact omegaFiniteFreeResponse_unique_potential ws hneW h
      V U F E hV hU'

theorem omegaNestedPinnedMismatch_outside
    (vs : List (OmegaNode TreeN.zero))
    (g h U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hagree : ∀ v, InL v vs → h v = g v)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (x : OmegaNode TreeN.zero)
    (hdiff : h x ≠ U x) :
    ¬ InL x vs := by
  intro hx
  have he : h x = U x := by
    calc
      h x = g x := hagree x hx
      _ = U x := (hU.1 x hx).symm
  exact hdiff he

theorem omegaNestedPinnedMismatch_energy_gap
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → h v = g v)
    (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F)
    (x : OmegaNode TreeN.zero)
    (hx : InL x ws)
    (hdiff : h x ≠ U x) :
    ¬ InL x vs ∧ E ≤ F ∧ E ≠ F := by
  have hNotOld : ¬ InL x vs :=
    omegaNestedPinnedMismatch_outside vs g h U E hagree hU x hdiff
  have hLE : E ≤ F :=
    omegaFiniteFreeEnergy_nested_lower vs ws hsubset g h hagree E F
      ⟨U, hU⟩ ⟨V, hV⟩
  have hNE : E ≠ F := by
    intro he
    have hTrace : ∀ v, InL v ws → h v = U v :=
      (omegaNestedPinnedFreeEnergy_eq_iff_harmonicTrace vs ws hne
        hsubset g h U V hagree E F hU hV).mp he
    exact hdiff (hTrace x hx)
  exact ⟨hNotOld, hLE, hNE⟩

end Rootless
end LocalStar
