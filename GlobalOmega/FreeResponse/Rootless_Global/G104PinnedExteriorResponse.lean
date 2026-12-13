import Rootless_Global.G101IndependentMultiTerminalUniqueness
import Rootless_Global.G18SiblingUniqueness
import Rootless_Ends.H0CommonPast

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaPinnedTerminal_energy_ge_primitive
    (vs : List (OmegaNode TreeN.zero))
    (g h U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hagree : ∀ z, InL z vs → h z = g z)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (x : OmegaNode TreeN.zero)
    (hV : OmegaFiniteFreeResponse (x :: vs) h V F) : E ≤ F := by
  apply hU.2.2 V F
  · intro z hz
    exact (hV.1 z (Or.inr hz)).trans (hagree z hz)
  · exact hV.2.1

theorem omegaPinnedTerminal_energy_eq_iff_primitive
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hagree : ∀ z, InL z vs → h z = g z)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (x : OmegaNode TreeN.zero)
    (hV : OmegaFiniteFreeResponse (x :: vs) h V F) :
    E = F ↔ h x = U x := by
  constructor
  · intro he
    have hVold : OmegaFiniteFreeResponse vs g V F := by
      refine ⟨?_, hV.2.1, ?_⟩
      · intro z hz
        exact (hV.1 z (Or.inr hz)).trans (hagree z hz)
      · intro W M htrace hbound
        rw [← he]
        exact hU.2.2 W M htrace hbound
    have hUV : U = V := omegaFiniteFreeResponse_unique_potential_independent
      anchor vs ha g U V E F hU hVold
    exact (hV.1 x (Or.inl rfl)).symm.trans (congrFun hUV.symm x)
  · intro hx
    have hUnew : OmegaFiniteFreeResponse (x :: vs) h U E := by
      refine ⟨?_, hU.2.1, ?_⟩
      · intro z hz
        cases hz with
        | inl he =>
            subst z
            exact hx.symm
        | inr hz =>
            exact (hU.1 z hz).trans (hagree z hz).symm
      · intro W M htrace hbound
        apply hU.2.2 W M
        · intro z hz
          exact (htrace z (Or.inr hz)).trans (hagree z hz)
        · exact hbound
    exact omegaFreeResponse_energy_unique_primitive (x :: vs) h U V E F hUnew hV

theorem omegaPinnedTerminal_energy_lt_of_mismatch_primitive
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hagree : ∀ z, InL z vs → h z = g z)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (x : OmegaNode TreeN.zero)
    (hV : OmegaFiniteFreeResponse (x :: vs) h V F)
    (hmismatch : h x ≠ U x) : E < F := by
  apply TOField.lt_of_le_of_ne
    (omegaPinnedTerminal_energy_ge_primitive vs g h U V E F hagree hU x hV)
  intro he
  exact hmismatch ((omegaPinnedTerminal_energy_eq_iff_primitive
    anchor vs ha g h U V E F hagree hU x hV).mp he)

theorem omegaSiblingFreeResponse_parent_eq_center
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E) :
    U (omegaParent TreeN.zero v) = U v := by
  let e : OmegaOrientedEdge TreeN.zero :=
    (omegaParent TreeN.zero v, omegaIncoming TreeN.zero v)
  have he : ¬ InL e (omegaSiblingEdges v cs) := by
    intro hm
    obtain ⟨c, _, hc⟩ := inL_mapL_inv hm
    have hp : omegaParent TreeN.zero v = v := congrArg Prod.fst hc
    exact (omega_parent_ne_self TreeN.zero v) hp
  have hd := omegaFiniteFreeResponse_finiteSiblings_exterior_drop
    v cs hcs hne g U E hU e he
  change U (omegaParent TreeN.zero v) +
    -U (omegaStep TreeN.zero (omegaParent TreeN.zero v)
      (omegaIncoming TreeN.zero v)) = 𝟘 at hd
  rw [omegaStep_parent] at hd
  exact (LocalStar.sub_eq_zero_iff _ _).mp hd

theorem omegaSiblingFreeResponse_parent_eq_mean
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E) :
    U (omegaParent TreeN.zero v) = omegaSiblingMean v cs g := by
  exact (omegaSiblingFreeResponse_parent_eq_center v cs hcs hne g U E hU).trans
    (omegaFiniteFreeResponse_finiteSiblings_center_unique v cs hcs hne g U E hU)

theorem omegaSiblingPinnedParent_energy_lt_of_mismatch
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g h U V : OmegaNode TreeN.zero → QStar) (E F : QStar)
    (hagree : ∀ z, InL z (omegaSiblingTerminals v cs) → h z = g z)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E)
    (hV : OmegaFiniteFreeResponse
      (omegaParent TreeN.zero v :: omegaSiblingTerminals v cs) h V F)
    (hmismatch : h (omegaParent TreeN.zero v) ≠ omegaSiblingMean v cs g) : E < F := by
  have hmean := omegaSiblingFreeResponse_parent_eq_mean v cs hcs hne g U E hU
  obtain ⟨c, hc⟩ := hne
  have ha : InL (omegaStep TreeN.zero v c) (omegaSiblingTerminals v cs) :=
    inL_mapL (fun d => omegaStep TreeN.zero v d) hc
  apply omegaPinnedTerminal_energy_lt_of_mismatch_primitive
    (omegaStep TreeN.zero v c) (omegaSiblingTerminals v cs) ha
    g h U V E F hagree hU (omegaParent TreeN.zero v) hV
  rw [hmean]
  exact hmismatch

theorem omegaSiblingPinnedParent_strict_exists
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g h U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hagree : ∀ z, InL z (omegaSiblingTerminals v cs) → h z = g z)
    (hU : OmegaFiniteFreeResponse (omegaSiblingTerminals v cs) g U E)
    (hmismatch : h (omegaParent TreeN.zero v) ≠ omegaSiblingMean v cs g) :
    ∃ V F, OmegaFiniteFreeResponse
      (omegaParent TreeN.zero v :: omegaSiblingTerminals v cs) h V F ∧ E < F := by
  obtain ⟨V, F, hV⟩ := omegaFiniteFreeResponse_exists_independent
    (omegaParent TreeN.zero v)
    (omegaParent TreeN.zero v :: omegaSiblingTerminals v cs) (Or.inl rfl) h
  exact ⟨V, F, hV, omegaSiblingPinnedParent_energy_lt_of_mismatch
    v cs hcs hne g h U V E F hagree hU hV hmismatch⟩

end Rootless
end LocalStar
