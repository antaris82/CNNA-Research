import Rootless_Global.G0j12IntrinsicFiniteTerminals
import Rootless_Global.G0uPrimitiveResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaFiniteFreeEnergy
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E : QStar) : Prop :=
  ∃ U, OmegaFiniteFreeResponse vs g U E

theorem omegaFiniteFreeResponse_exists
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar, ∃ E : QStar,
      OmegaFiniteFreeResponse vs g U E := by
  obtain ⟨U, hU, _⟩ := omegaFiniteFreeOptimal_exists_unique vs hne g
  obtain ⟨htrace, E, hbound, hmin⟩ := hU
  exact ⟨U, E, htrace, hbound, hmin⟩

theorem omegaFiniteFreeResponse_unique_potential
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs g V M) : U = V := by
  exact omegaFiniteFreeOptimal_unique vs hne g U V
    ⟨hU.1, E, hU.2.1, hU.2.2⟩
    ⟨hV.1, M, hV.2.1, hV.2.2⟩

theorem omegaFiniteFreeResponse_unique_energy
    (vs : List (OmegaNode TreeN.zero))
    (g U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs g V M) : E = M := by
  have hEM : E ≤ M := hU.2.2 V M hV.1 hV.2.1
  have hME : M ≤ E := hV.2.2 U E hU.1 hU.2.1
  exact TOField.le_antisymm hEM hME

theorem omegaFiniteFreeResponse_unique
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U V : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs g V M) :
    U = V ∧ E = M :=
  ⟨omegaFiniteFreeResponse_unique_potential vs hne g U V E M hU hV,
    omegaFiniteFreeResponse_unique_energy vs g U V E M hU hV⟩

theorem omegaFiniteFreeEnergy_exists
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ E : QStar, OmegaFiniteFreeEnergy vs g E := by
  obtain ⟨U, E, h⟩ := omegaFiniteFreeResponse_exists vs hne g
  exact ⟨E, U, h⟩

theorem omegaFiniteFreeEnergy_unique
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E M : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hM : OmegaFiniteFreeEnergy vs g M) : E = M := by
  obtain ⟨U, hU⟩ := hE
  obtain ⟨V, hV⟩ := hM
  exact omegaFiniteFreeResponse_unique_energy vs g U V E M hU hV

theorem omegaFiniteFreeEnergy_nonneg
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E) : 𝟘 ≤ E := by
  obtain ⟨U, hU⟩ := hE
  exact omegaEnergyBound_nonneg TreeN.zero U E hU.2.1

theorem omegaFiniteFreeEnergy_congr_support
    (vs ws : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (hmem : ∀ v, InL v vs ↔ InL v ws) (E : QStar) :
    OmegaFiniteFreeEnergy vs g E ↔ OmegaFiniteFreeEnergy ws g E := by
  constructor
  · intro hE
    obtain ⟨U, hTrace, hBound, hMin⟩ := hE
    refine ⟨U, ?_, hBound, ?_⟩
    · intro v hv
      exact hTrace v ((hmem v).mpr hv)
    · intro V M hTraceV hBoundV
      apply hMin V M
      · intro v hv
        exact hTraceV v ((hmem v).mp hv)
      · exact hBoundV
  · intro hE
    obtain ⟨U, hTrace, hBound, hMin⟩ := hE
    refine ⟨U, ?_, hBound, ?_⟩
    · intro v hv
      exact hTrace v ((hmem v).mp hv)
    · intro V M hTraceV hBoundV
      apply hMin V M
      · intro v hv
        exact hTraceV v ((hmem v).mpr hv)
      · exact hBoundV

theorem omegaFiniteFreeEnergy_congr_values
    (vs : List (OmegaNode TreeN.zero))
    (g k : OmegaNode TreeN.zero → QStar)
    (hag : ∀ v, InL v vs → g v = k v) (E : QStar) :
    OmegaFiniteFreeEnergy vs g E ↔ OmegaFiniteFreeEnergy vs k E := by
  constructor
  · intro hE
    obtain ⟨U, hTrace, hBound, hMin⟩ := hE
    refine ⟨U, ?_, hBound, ?_⟩
    · intro v hv
      exact (hTrace v hv).trans (hag v hv)
    · intro V M hTraceV hBoundV
      apply hMin V M
      · intro v hv
        exact (hTraceV v hv).trans (hag v hv).symm
      · exact hBoundV
  · intro hE
    obtain ⟨U, hTrace, hBound, hMin⟩ := hE
    refine ⟨U, ?_, hBound, ?_⟩
    · intro v hv
      exact (hTrace v hv).trans (hag v hv).symm
    · intro V M hTraceV hBoundV
      apply hMin V M
      · intro v hv
        exact (hTraceV v hv).trans (hag v hv)
      · exact hBoundV

theorem omegaFiniteFreeEnergy_mono
    (vs ws : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (hsubset : ∀ v, InL v vs → InL v ws)
    (E F : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hF : OmegaFiniteFreeEnergy ws g F) : E ≤ F := by
  obtain ⟨_, _, _, hMin⟩ := hE
  obtain ⟨U, hTrace, hBound, _⟩ := hF
  apply hMin U F
  · intro v hv
    exact hTrace v (hsubset v hv)
  · exact hBound

theorem omegaFiniteFreeEnergy_zero_iff_constant
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E) :
    E = 𝟘 ↔ ∃ a : QStar, ∀ v, InL v vs → g v = a := by
  constructor
  · intro hZero
    obtain ⟨U, hTrace, hBound, _⟩ := hE
    have hb0 : omegaEnergyBound TreeN.zero U 𝟘 := by
      rw [hZero] at hBound
      exact hBound
    refine ⟨U (OmegaNode.spine TreeZ.zeroZ), ?_⟩
    intro v hv
    exact (hTrace v hv).symm.trans (omegaZeroEnergy_global_constant U hb0 v)
  · intro hc
    obtain ⟨a, ha⟩ := hc
    obtain ⟨U, _, hBound, hMin⟩ := hE
    have hConstBound : omegaEnergyBound TreeN.zero (fun _ => a) 𝟘 :=
      (omegaConstant_global_free_minimal a).1
    have hConstTrace : ∀ v, InL v vs → (fun _ : OmegaNode TreeN.zero => a) v = g v := by
      intro v hv
      exact (ha v hv).symm
    have hE0 : E ≤ 𝟘 := hMin (fun _ => a) 𝟘 hConstTrace hConstBound
    have h0E : 𝟘 ≤ E := omegaEnergyBound_nonneg TreeN.zero U E hBound
    exact TOField.le_antisymm hE0 h0E

end Rootless
end LocalStar
