import Rootless_Global.G0j20IntrinsicDtNMatrixAction

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteFreeResponse_refines_trace
    (vs ws : List (OmegaNode TreeN.zero))
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    OmegaFiniteFreeResponse ws U U E := by
  obtain ⟨htrace, hbound, hminimal⟩ := hU
  refine ⟨?_, hbound, ?_⟩
  · intro v hv
    rfl
  · intro V M hV hM
    apply hminimal V M
    · intro v hv
      exact (hV v (hsubset v hv)).trans (htrace v hv)
    · exact hM

theorem omegaFiniteFreeResponse_nested_coherence
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws U V F) :
    V = U ∧ F = E := by
  obtain ⟨v, hv⟩ := hne
  have hneW : ∃ v, InL v ws := ⟨v, hsubset v hv⟩
  have href : OmegaFiniteFreeResponse ws U U E :=
    omegaFiniteFreeResponse_refines_trace vs ws hsubset g U E hU
  exact omegaFiniteFreeResponse_unique ws hneW U V U F E hV href

theorem omegaFiniteFreeEnergy_nested_lower
    (vs ws : List (OmegaNode TreeN.zero))
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → h v = g v)
    (E F : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hF : OmegaFiniteFreeEnergy ws h F) : E ≤ F := by
  obtain ⟨U, hU⟩ := hE
  obtain ⟨V, hV⟩ := hF
  apply hU.2.2 V F
  · intro v hv
    exact (hV.1 v (hsubset v hv)).trans (hagree v hv)
  · exact hV.2.1

theorem omegaFiniteFreeEnergy_nested_variational
    (vs ws : List (OmegaNode TreeN.zero))
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E) :
    (∀ h : OmegaNode TreeN.zero → QStar, ∀ F : QStar,
        (∀ v, InL v vs → h v = g v) →
        OmegaFiniteFreeEnergy ws h F → E ≤ F) ∧
      ∃ h : OmegaNode TreeN.zero → QStar,
        (∀ v, InL v vs → h v = g v) ∧
          OmegaFiniteFreeEnergy ws h E := by
  obtain ⟨U, hU⟩ := hE
  constructor
  · intro h F hagree hF
    exact omegaFiniteFreeEnergy_nested_lower vs ws hsubset g h
      hagree E F ⟨U, hU⟩ hF
  · exact ⟨U, hU.1, U,
      omegaFiniteFreeResponse_refines_trace vs ws hsubset g U E hU⟩

theorem omegaFiniteFreeResponse_nested_rigidity
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (hagree : ∀ v, InL v vs → h v = g v)
    (E F : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse ws h V F)
    (hFE : F = E) : V = U := by
  have hVtrace : ∀ v, InL v vs → V v = g v := by
    intro v hv
    exact (hV.1 v (hsubset v hv)).trans (hagree v hv)
  have hVbound : omegaEnergyBound TreeN.zero V E := by
    rw [← hFE]
    exact hV.2.1
  have hVsmall : OmegaFiniteFreeResponse vs g V E :=
    ⟨hVtrace, hVbound, hU.2.2⟩
  exact omegaFiniteFreeResponse_unique_potential vs hne g V U E E
    hVsmall hU

theorem omegaFiniteFreeCrossEnergy_nested_trace
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g h U V : OmegaNode TreeN.zero → QStar)
    (E F B : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs h V F)
    (hB : OmegaFiniteFreeCrossEnergy vs g h B) :
    OmegaFiniteFreeCrossEnergy ws U V B := by
  obtain ⟨G, hsum⟩ :=
    omegaFiniteFreeResponse_add vs hne g h U V E F hU hV
  obtain ⟨E', F', G', he', hf', hg', hpol⟩ := hB
  have he : E' = E :=
    omegaFiniteFreeEnergy_unique vs g E' E he' ⟨U, hU⟩
  have hf : F' = F :=
    omegaFiniteFreeEnergy_unique vs h F' F hf' ⟨V, hV⟩
  have hg : G' = G :=
    omegaFiniteFreeEnergy_unique vs (fun v => g v + h v)
      G' G hg' ⟨fun v => U v + V v, hsum⟩
  rw [he, hf, hg] at hpol
  refine ⟨E, F, G, ?_, ?_, ?_, hpol⟩
  · exact ⟨U, omegaFiniteFreeResponse_refines_trace vs ws hsubset g U E hU⟩
  · exact ⟨V, omegaFiniteFreeResponse_refines_trace vs ws hsubset h V F hV⟩
  · exact ⟨fun v => U v + V v,
      omegaFiniteFreeResponse_refines_trace vs ws hsubset
        (fun v => g v + h v) (fun v => U v + V v) G hsum⟩

def OmegaFiniteEliminatedEnergy
    (vs ws : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E : QStar) : Prop :=
  (∃ h : OmegaNode TreeN.zero → QStar,
      (∀ v, InL v vs → h v = g v) ∧
        OmegaFiniteFreeEnergy ws h E) ∧
    ∀ h : OmegaNode TreeN.zero → QStar, ∀ F : QStar,
      (∀ v, InL v vs → h v = g v) →
      OmegaFiniteFreeEnergy ws h F → E ≤ F

theorem omegaFiniteEliminatedEnergy_iff
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g : OmegaNode TreeN.zero → QStar) (E : QStar) :
    OmegaFiniteEliminatedEnergy vs ws g E ↔
      OmegaFiniteFreeEnergy vs g E := by
  constructor
  · intro hElim
    obtain ⟨D, hD⟩ := omegaFiniteFreeEnergy_exists vs hne g
    obtain ⟨h, hagree, hF⟩ := hElim.1
    have hDE : D ≤ E :=
      omegaFiniteFreeEnergy_nested_lower vs ws hsubset g h
        hagree D E hD hF
    obtain ⟨U, hU⟩ := hD
    have hUT : OmegaFiniteFreeEnergy ws U D :=
      ⟨U, omegaFiniteFreeResponse_refines_trace vs ws
        hsubset g U D hU⟩
    have hED : E ≤ D := hElim.2 U D hU.1 hUT
    have heq : E = D := TOField.le_antisymm hED hDE
    rw [heq]
    exact ⟨U, hU⟩
  · intro hE
    obtain ⟨hMin, hAttain⟩ :=
      omegaFiniteFreeEnergy_nested_variational vs ws hsubset g E hE
    exact ⟨hAttain, hMin⟩

theorem omegaFiniteEliminatedEnergy_unique
    (vs ws : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (g : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hE : OmegaFiniteEliminatedEnergy vs ws g E)
    (hF : OmegaFiniteEliminatedEnergy vs ws g F) : E = F := by
  exact omegaFiniteFreeEnergy_unique vs g E F
    ((omegaFiniteEliminatedEnergy_iff vs ws hne hsubset g E).mp hE)
    ((omegaFiniteEliminatedEnergy_iff vs ws hne hsubset g F).mp hF)

end Rootless
end LocalStar
