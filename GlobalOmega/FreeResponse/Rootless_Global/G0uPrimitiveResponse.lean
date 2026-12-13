import Rootless_Global.G0tPrimitiveEdgeCut

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaFiniteFreeResponse
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar) : Prop :=
  (∀ v, InL v vs → U v = g v) ∧
    omegaEnergyBound TreeN.zero U E ∧
      ∀ V : OmegaNode TreeN.zero → QStar, ∀ M : QStar,
        (∀ v, InL v vs → V v = g v) →
        omegaEnergyBound TreeN.zero V M → E ≤ M

theorem omegaPrimitiveFreeResponse_const
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (a : QStar)
    (hg : ∀ v, InL v vs → g v = a) :
    OmegaFiniteFreeResponse vs g (fun _ => a) 𝟘 := by
  constructor
  · intro v hv
    exact (hg v hv).symm
  · constructor
    · intro F _
      rw [omegaEnergyOn_const]
      exact TOField.le_refl _
    · intro V M _ hM
      exact omegaEnergyBound_nonneg TreeN.zero V M hM

theorem omegaPrimitiveFreeResponse_const_exists
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (a : QStar)
    (hg : ∀ v, InL v vs → g v = a) :
    ∃ U : OmegaNode TreeN.zero → QStar, ∃ E : QStar,
      OmegaFiniteFreeResponse vs g U E := by
  exact ⟨fun _ => a, 𝟘, omegaPrimitiveFreeResponse_const vs g a hg⟩

theorem omegaPrimitiveFreeResponse_const_unique
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U : OmegaNode TreeN.zero → QStar) (a E : QStar)
    (hg : ∀ v, InL v vs → g v = a)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    U = (fun _ => a) ∧ E = 𝟘 := by
  have hconst := omegaPrimitiveFreeResponse_const vs g a hg
  have hE : E = 𝟘 :=
    TOField.le_antisymm
      (hU.2.2 (fun _ => a) 𝟘 hconst.1 hconst.2.1)
      (omegaEnergyBound_nonneg TreeN.zero U E hU.2.1)
  have hzero : omegaEnergyBound TreeN.zero U 𝟘 := by
    rw [← hE]
    exact hU.2.1
  obtain ⟨v, hv⟩ := hne
  have hvU : U v = a := (hU.1 v hv).trans (hg v hv)
  constructor
  · funext w
    change U w = a
    exact (omegaEnergyBound_zero_reachable TreeN.zero U hzero
      (omega_primitive_connected w v)).trans hvU
  · exact hE

theorem omegaFiniteFreeResponse_primitiveEdge
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse [v, omegaStep TreeN.zero v c] g
      (omegaPrimitiveCutPotential v c (g v) (g (omegaStep TreeN.zero v c)))
      ((g v + -g (omegaStep TreeN.zero v c)) *
        (g v + -g (omegaStep TreeN.zero v c))) := by
  constructor
  · intro w hw
    change w = v ∨ w = omegaStep TreeN.zero v c ∨ False at hw
    cases hw with
    | inl h =>
      subst w
      exact omegaPrimitiveCutPotential_trace_parent v c _ _
    | inr h =>
      cases h with
      | inl h =>
        subst w
        exact omegaPrimitiveCutPotential_trace_child v c _ _
      | inr h => exact False.elim h
  · constructor
    · exact omegaPrimitiveCutPotential_energyBound v c _ _
    · intro V M hV hM
      have hp : V v = g v := hV v (Or.inl rfl)
      have hc : V (omegaStep TreeN.zero v c) =
          g (omegaStep TreeN.zero v c) :=
        hV (omegaStep TreeN.zero v c) (Or.inr (Or.inl rfl))
      exact (omegaPrimitiveCutPotential_global_minimal v c _ _ V M hp hc hM).2

theorem omegaFiniteFreeResponse_primitiveEdge_exists
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar, ∃ E : QStar,
      OmegaFiniteFreeResponse [v, omegaStep TreeN.zero v c] g U E := by
  exact ⟨omegaPrimitiveCutPotential v c (g v) (g (omegaStep TreeN.zero v c)),
    (g v + -g (omegaStep TreeN.zero v c)) *
      (g v + -g (omegaStep TreeN.zero v c)),
    omegaFiniteFreeResponse_primitiveEdge v c g⟩

end Rootless
end LocalStar
