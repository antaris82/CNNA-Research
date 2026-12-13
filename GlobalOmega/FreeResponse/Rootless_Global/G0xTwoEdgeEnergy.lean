import Rootless_Global.G0j2GlobalEnergyCore
import Foundation.OrderEstimates
import Rootless_Global.G0yFiniteCutSuperposition

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omega_two_forward_edges_distinct (axis : TreeN)
    (v : OmegaNode axis) (c d : TreeN) :
    (v, c) ≠ (omegaStep axis v c, d) := by
  intro h
  have hv : v = omegaStep axis v c := congrArg Prod.fst h
  exact omegaHeight_step_ne axis v c (congrArg (omegaHeight axis) hv.symm)

theorem omega_two_forward_energy_lower_bound (axis : TreeN)
    (v : OmegaNode axis) (c d : TreeN)
    (U : OmegaNode axis → QStar) (M : QStar)
    (hM : omegaEnergyBound axis U M) :
    (U v + -U (omegaStep axis (omegaStep axis v c) d)) *
      (U v + -U (omegaStep axis (omegaStep axis v c) d)) ≤
        (𝟙 + 𝟙) * M := by
  let e : OmegaOrientedEdge axis := (v, c)
  let f : OmegaOrientedEdge axis := (omegaStep axis v c, d)
  have hef : e ≠ f := omega_two_forward_edges_distinct axis v c d
  have hnodup : NodupL [e, f] := by
    constructor
    · intro h
      cases h with
      | inl h => exact hef h
      | inr h => exact h.elim
    · exact ⟨(fun h => h.elim), trivial⟩
  have hsum := hM [e, f] hnodup
  change omegaEdgeCost axis U e + (omegaEdgeCost axis U f + 𝟘) ≤ M at hsum
  rw [CSR.add_zero] at hsum
  let x : QStar := omegaEdgeDrop axis U e
  let y : QStar := omegaEdgeDrop axis U f
  have hxy : x + y = U v + -U (omegaStep axis (omegaStep axis v c) d) := by
    change (U v + -U (omegaStep axis v c)) +
      (U (omegaStep axis v c) + -U (omegaStep axis (omegaStep axis v c) d)) = _
    exact CRing.sub_add_sub _ _ _
  have hu := LocalStar.Energy.edge_upper (-y) x
  rw [neg_neg, neg_mul_neg, ← CSR.left_distrib] at hu
  rw [hxy] at hu
  have hcost : x * x + y * y ≤ M := by
    exact hsum
  have htwo : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := by
    have h := add_le_add (TOField.zero_le_one (K := QStar))
      (TOField.zero_le_one (K := QStar))
    rw [CSR.zero_add] at h
    exact h
  exact TOField.le_trans hu (mul_le_mul_of_nonneg_left htwo hcost)

def omegaTwoForwardCutPotential
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (a m b : QStar) (u : OmegaNode TreeN.zero) : QStar :=
  omegaFiniteCutSum a
    [((v, c), m + -a), ((omegaStep TreeN.zero v c, d), b + -m)] u

theorem omegaTwoForwardCutPotential_trace_start
    (v : OmegaNode TreeN.zero) (c d : TreeN) (a m b : QStar) :
    omegaTwoForwardCutPotential v c d a m b v = a := by
  have h1 : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) v :=
    omega_not_inCone_child_parent TreeN.zero v c
  have h2 : ¬ OmegaInCone TreeN.zero
      (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) v := by
    intro h
    obtain ⟨t, ht⟩ := h
    apply h1
    refine ⟨t ++ [d], ?_⟩
    rw [omega_descend_append_one]
    exact ht
  change a +
    (omegaPrimitiveCutPotential v c 𝟘 (m + -a) v +
      (omegaPrimitiveCutPotential (omegaStep TreeN.zero v c) d 𝟘 (b + -m) v + 𝟘)) = a
  rw [omegaPrimitiveCutPotential_outside v c 𝟘 (m + -a) v h1,
    omegaPrimitiveCutPotential_outside (omegaStep TreeN.zero v c) d 𝟘 (b + -m) v h2,
    CSR.zero_add, CSR.zero_add, CSR.add_zero]

theorem omegaTwoForwardCutPotential_trace_middle
    (v : OmegaNode TreeN.zero) (c d : TreeN) (a m b : QStar) :
    omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c) = m := by
  have h1 : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c)
      (omegaStep TreeN.zero v c) := ⟨[], rfl⟩
  have h2 : ¬ OmegaInCone TreeN.zero
      (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)
      (omegaStep TreeN.zero v c) :=
    omega_not_inCone_child_parent TreeN.zero (omegaStep TreeN.zero v c) d
  change a +
    (omegaPrimitiveCutPotential v c 𝟘 (m + -a) (omegaStep TreeN.zero v c) +
      (omegaPrimitiveCutPotential (omegaStep TreeN.zero v c) d 𝟘 (b + -m)
        (omegaStep TreeN.zero v c) + 𝟘)) = m
  rw [omegaPrimitiveCutPotential_inside v c 𝟘 (m + -a) _ h1,
    omegaPrimitiveCutPotential_outside (omegaStep TreeN.zero v c) d 𝟘 (b + -m) _ h2,
    CSR.zero_add, CSR.add_zero, CSR.add_comm a (m + -a), LocalStar.sub_add_cancel']

theorem omegaTwoForwardCutPotential_trace_end
    (v : OmegaNode TreeN.zero) (c d : TreeN) (a m b : QStar) :
    omegaTwoForwardCutPotential v c d a m b
      (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) = b := by
  have h1 : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c)
      (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) := ⟨[d], rfl⟩
  have h2 : OmegaInCone TreeN.zero
      (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)
      (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) := ⟨[], rfl⟩
  change a +
    (omegaPrimitiveCutPotential v c 𝟘 (m + -a)
        (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) +
      (omegaPrimitiveCutPotential (omegaStep TreeN.zero v c) d 𝟘 (b + -m)
        (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) + 𝟘)) = b
  rw [omegaPrimitiveCutPotential_inside v c 𝟘 (m + -a) _ h1,
    omegaPrimitiveCutPotential_inside (omegaStep TreeN.zero v c) d 𝟘 (b + -m) _ h2,
    CSR.add_zero, ← CSR.add_assoc, CSR.add_comm a (m + -a),
    LocalStar.sub_add_cancel', CSR.add_comm m (b + -m), LocalStar.sub_add_cancel']

theorem omegaTwoForwardCutPotential_boundedEnergy
    (v : OmegaNode TreeN.zero) (c d : TreeN) (a m b : QStar) :
    omegaBoundedEnergy TreeN.zero (omegaTwoForwardCutPotential v c d a m b) := by
  exact omegaFiniteCutSum_boundedEnergy a
    [((v, c), m + -a), ((omegaStep TreeN.zero v c, d), b + -m)]

end Rootless
end LocalStar
