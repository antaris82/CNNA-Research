import Rootless_Global.G101IndependentMultiTerminalUniqueness
import Rootless_Global.G71AffineEnergyPositivity
import Rootless_Global.G76AffineResponse
import Rootless_Global.G0j21IntrinsicTerminalElimination

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless

def p3bnUnitPin (r : OmegaNode TreeN.zero) (v : OmegaNode TreeN.zero) : QStar :=
  if v = r then 𝟙 else 𝟘

theorem p3bn_unit_pin_exists (vs : List (OmegaNode TreeN.zero)) (r : OmegaNode TreeN.zero)
    (hr : ¬ InL r vs) (hne : ∃ v, InL v vs) :
    ∃ W C, OmegaFiniteFreeResponse (r::vs) (p3bnUnitPin r) W C ∧
      (∀ v, InL v vs → W v = 𝟘) ∧ W r = 𝟙 ∧ 𝟘 < C := by
  obtain ⟨W,C,hW⟩ := omegaFiniteFreeResponse_exists_all_finite_independent (r::vs) (p3bnUnitPin r)
  have h1 : p3bnUnitPin r r = 𝟙 := by
    unfold p3bnUnitPin
    rw [ite_eq_left rfl]
  have h0 : ∀ v, InL v vs → p3bnUnitPin r v = 𝟘 := by
    intro v hv
    have hn : v ≠ r := fun he => hr (he ▸ hv)
    unfold p3bnUnitPin
    rw [ite_eq_right hn]
  obtain ⟨v,hv⟩ := hne
  exact ⟨W,C,hW,fun u hu => (hW.1 u (Or.inr hu)).trans (h0 u hu),
    (hW.1 r (Or.inl rfl)).trans h1,
    omegaFiniteFreeResponse_energy_pos_of_unit_data (r::vs) (p3bnUnitPin r) W C hW r v
      (Or.inl rfl) (Or.inr hv) h1 (h0 v hv)⟩

theorem p3bn_global_pin_affine (vs : List (OmegaNode TreeN.zero)) (r : OmegaNode TreeN.zero)
    (g U W : OmegaNode TreeN.zero → QStar) (E C a : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hW : OmegaFiniteFreeResponse (r::vs) (p3bnUnitPin r) W C)
    (hw : ∀ v, InL v vs → W v = 𝟘) :
    OmegaFiniteFreeResponse (r::vs) (fun v => U v + a * p3bnUnitPin r v)
      (fun v => U v + a * W v) (E + (a*a)*C) := by
  have hU' := omegaFiniteFreeResponse_refines_trace vs (r::vs) (fun v hv => Or.inr hv) g U E hU
  let F := omegaComputedTerminalHullEdges r (r::vs)
  have hE : omegaEnergyOn TreeN.zero U F = E :=
    omegaFreeResponse_computedHull_saturates r (r::vs) U U E hU'
  have hL : omegaFiniteDirichletLeast TreeN.zero F (fun v => InL v vs) g U := by
    constructor
    · exact hU.1
    · intro V hV
      let Z := omegaFiniteCutTruncation r F V
      have hz : ∀ v, InL v vs → Z v = g v := by
        intro v hv
        exact (omegaComputedTerminalHull_trace_preserved r (r::vs) V v (Or.inr hv)).trans (hV v hv)
      change omegaEnergyOn TreeN.zero U F ≤ omegaEnergyOn TreeN.zero V F
      rw [hE]
      exact hU.2.2 Z (omegaEnergyOn TreeN.zero V F) hz
        (omegaFiniteCutTruncation_globalBound r F (omegaComputedTerminalHullEdges_nodup r (r::vs)) V)
  have ho := omegaFiniteDirichletLeast_orthogonal TreeN.zero F (fun v => InL v vs) g U W hL hw
  have ha := omegaFiniteFreeResponse_affine_computedHull r (r::vs) U (p3bnUnitPin r) U W E C a hU' hW
  change omegaFiniteCrossEnergy TreeN.zero (omegaComputedTerminalHullEdges r (r::vs)) U W = 𝟘 at ho
  rw [ho,mul_zero,add_zero] at ha
  exact ha

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bnUnitPin
#print axioms LocalStar.Rootless.p3bn_unit_pin_exists

#print axioms LocalStar.Rootless.p3bn_global_pin_affine
