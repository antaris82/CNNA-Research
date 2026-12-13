import Rootless_Global.G0xTwoEdgeEnergy
import Rootless_Global.G0uPrimitiveResponse
import Rootless_Global.G14RationalMidpoint

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaTwoForwardCutPotential_energyBound
    (v : OmegaNode TreeN.zero) (c d : TreeN) (a m b : QStar) :
    omegaEnergyBound TreeN.zero (omegaTwoForwardCutPotential v c d a m b)
      ((a + -m) * (a + -m) + (m + -b) * (m + -b)) := by
  let e : OmegaOrientedEdge TreeN.zero := (v, c)
  let f : OmegaOrientedEdge TreeN.zero := (omegaStep TreeN.zero v c, d)
  have hef : e ≠ f := omega_two_forward_edges_distinct TreeN.zero v c d
  have hF : NodupL [e, f] := by
    constructor
    · intro h
      cases h with
      | inl h => exact hef h
      | inr h => exact h.elim
    · exact ⟨(fun h => h.elim), trivial⟩
  have hz : ∀ edge, ¬ InL edge [e, f] →
      omegaEdgeCost TreeN.zero (omegaTwoForwardCutPotential v c d a m b) edge = 𝟘 := by
    intro edge he
    have hd := omegaFiniteCutSum_noExterior a
      [((v, c), m + -a), ((omegaStep TreeN.zero v c, d), b + -m)] edge he
    change omegaEdgeDrop TreeN.zero (omegaTwoForwardCutPotential v c d a m b) edge = 𝟘 at hd
    unfold omegaEdgeCost
    rw [hd, zero_mul]
  intro G hG
  have hs := omegaSupportedSum_le [e, f] G hF hG
    (omegaEdgeCost TreeN.zero (omegaTwoForwardCutPotential v c d a m b))
    (fun edge => mul_self_nonneg _) hz
  change omegaEnergyOn TreeN.zero (omegaTwoForwardCutPotential v c d a m b) G ≤
    omegaEdgeCost TreeN.zero (omegaTwoForwardCutPotential v c d a m b) e +
      (omegaEdgeCost TreeN.zero (omegaTwoForwardCutPotential v c d a m b) f + 𝟘) at hs
  apply TOField.le_trans hs
  apply TOField.le_of_eq
  change (omegaTwoForwardCutPotential v c d a m b v +
      -omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c)) *
      (omegaTwoForwardCutPotential v c d a m b v +
      -omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c)) +
    ((omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c) +
      -omegaTwoForwardCutPotential v c d a m b
        (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) *
      (omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c) +
      -omegaTwoForwardCutPotential v c d a m b
        (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) + 𝟘) = _
  rw [omegaTwoForwardCutPotential_trace_start,
    omegaTwoForwardCutPotential_trace_middle,
    omegaTwoForwardCutPotential_trace_end, CSR.add_zero]

theorem omegaTwoForwardCutPotential_le_every_bound
    (v : OmegaNode TreeN.zero) (c d : TreeN) (a m b M : QStar)
    (hM : omegaEnergyBound TreeN.zero (omegaTwoForwardCutPotential v c d a m b) M) :
    (a + -m) * (a + -m) + (m + -b) * (m + -b) ≤ M := by
  have hef := omega_two_forward_edges_distinct TreeN.zero v c d
  have hF : NodupL [(v, c), (omegaStep TreeN.zero v c, d)] := by
    constructor
    · intro h
      cases h with
      | inl h => exact hef h
      | inr h => exact h.elim
    · exact ⟨(fun h => h.elim), trivial⟩
  have hs := hM [(v, c), (omegaStep TreeN.zero v c, d)] hF
  change (omegaTwoForwardCutPotential v c d a m b v +
      -omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c)) *
      (omegaTwoForwardCutPotential v c d a m b v +
      -omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c)) +
    ((omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c) +
      -omegaTwoForwardCutPotential v c d a m b
        (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) *
      (omegaTwoForwardCutPotential v c d a m b (omegaStep TreeN.zero v c) +
      -omegaTwoForwardCutPotential v c d a m b
        (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) + 𝟘) ≤ M at hs
  rw [omegaTwoForwardCutPotential_trace_start,
    omegaTwoForwardCutPotential_trace_middle,
    omegaTwoForwardCutPotential_trace_end, CSR.add_zero] at hs
  exact hs

theorem omegaFiniteFreeResponse_twoForwardEdges
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse
      [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g
      (omegaTwoForwardCutPotential v c d (g v)
        (omegaRationalMidpoint (g v)
          (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)))
        (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)))
      ((g v + -omegaRationalMidpoint (g v)
          (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d))) *
        (g v + -omegaRationalMidpoint (g v)
          (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d))) +
        (omegaRationalMidpoint (g v)
          (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) +
            -g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) *
        (omegaRationalMidpoint (g v)
          (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) +
            -g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d))) := by
  let w := omegaStep TreeN.zero v c
  let z := omegaStep TreeN.zero w d
  let a := g v
  let b := g z
  let m := omegaRationalMidpoint a b
  change OmegaFiniteFreeResponse [v, z] g
    (omegaTwoForwardCutPotential v c d a m b)
    ((a + -m) * (a + -m) + (m + -b) * (m + -b))
  constructor
  · intro x hx
    change x = v ∨ x = z ∨ False at hx
    cases hx with
    | inl h =>
      subst x
      exact omegaTwoForwardCutPotential_trace_start v c d a m b
    | inr h =>
      cases h with
      | inl h =>
        subst x
        exact omegaTwoForwardCutPotential_trace_end v c d a m b
      | inr h => exact False.elim h
  · constructor
    · exact omegaTwoForwardCutPotential_energyBound v c d a m b
    · intro V M hV hM
      have hv : V v = a := hV v (Or.inl rfl)
      have hz : V z = b := hV z (Or.inr (Or.inl rfl))
      have hef : (v, c) ≠ (w, d) :=
        omega_two_forward_edges_distinct TreeN.zero v c d
      have hF : NodupL [(v, c), (w, d)] := by
        constructor
        · intro h
          cases h with
          | inl h => exact hef h
          | inr h => exact h.elim
        · exact ⟨(fun h => h.elim), trivial⟩
      have hs := hM [(v, c), (w, d)] hF
      change (V v + -V w) * (V v + -V w) +
        ((V w + -V z) * (V w + -V z) + 𝟘) ≤ M at hs
      rw [CSR.add_zero, hv, hz] at hs
      have hm : (a + -m) * (a + -m) + (m + -b) * (m + -b) ≤
          (a + -V w) * (a + -V w) + (V w + -b) * (V w + -b) :=
        omegaRationalMidpoint_min a b (V w)
      exact TOField.le_trans hm hs

theorem omegaFiniteFreeResponse_twoForwardEdges_exactEnergy
    (v : OmegaNode TreeN.zero) (c d : TreeN)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaFiniteFreeResponse
      [v, omegaStep TreeN.zero (omegaStep TreeN.zero v c) d] g
      (omegaTwoForwardCutPotential v c d (g v)
        (omegaRationalMidpoint (g v)
          (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)))
        (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)))
      (inv (𝟙 + 𝟙) *
        ((g v + -g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) *
          (g v + -g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)))) := by
  rw [← omegaRationalMidpoint_energy (g v)
    (g (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d))]
  exact omegaFiniteFreeResponse_twoForwardEdges v c d g

end Rootless
end LocalStar
