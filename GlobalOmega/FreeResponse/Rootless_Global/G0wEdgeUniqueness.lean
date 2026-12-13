import Rootless_Global.G0uPrimitiveResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaFiniteFreeResponse_primitiveEdge_energy
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse [v, omegaStep TreeN.zero v c] g U E) :
    E = (g v + -g (omegaStep TreeN.zero v c)) *
      (g v + -g (omegaStep TreeN.zero v c)) := by
  have hC := omegaFiniteFreeResponse_primitiveEdge v c g
  exact TOField.le_antisymm
    (hU.2.2 _ _ hC.1 hC.2.1)
    (hC.2.2 U E hU.1 hU.2.1)

theorem omegaFiniteFreeResponse_primitiveEdge_exterior_drop
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse [v, omegaStep TreeN.zero v c] g U E)
    (e : OmegaOrientedEdge TreeN.zero) (he : e ≠ (v, c)) :
    omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  have hp : U v = g v := hU.1 v (Or.inl rfl)
  have hc : U (omegaStep TreeN.zero v c) = g (omegaStep TreeN.zero v c) :=
    hU.1 (omegaStep TreeN.zero v c) (Or.inr (Or.inl rfl))
  have hE := omegaFiniteFreeResponse_primitiveEdge_energy v c g U E hU
  have hcost : omegaEdgeCost TreeN.zero U (v, c) = E := by
    unfold omegaEdgeCost omegaEdgeDrop omegaOutFlux
    rw [hp, hc, hE]
  have hnodup : NodupL [(v, c), e] := by
    constructor
    · intro h
      cases h with
      | inl h => exact he h.symm
      | inr h => exact h.elim
    · exact ⟨(fun h => h.elim), trivial⟩
  have hbound := hU.2.1 [(v, c), e] hnodup
  change omegaEdgeCost TreeN.zero U (v, c) +
    (omegaEdgeCost TreeN.zero U e + 𝟘) ≤ E at hbound
  rw [add_zero, hcost] at hbound
  have hle : omegaEdgeCost TreeN.zero U e ≤ 𝟘 := by
    apply TOField.le_of_add_le_add_left (z := E)
    rw [add_zero]
    exact hbound
  have hnonneg : 𝟘 ≤ omegaEdgeCost TreeN.zero U e := by
    unfold omegaEdgeCost
    exact mul_self_nonneg _
  have hzero : omegaEdgeCost TreeN.zero U e = 𝟘 :=
    TOField.le_antisymm hle hnonneg
  unfold omegaEdgeCost at hzero
  exact eq_zero_of_mul_self_eq_zero hzero

theorem omegaFiniteFreeResponse_primitiveEdge_unique
    (v : OmegaNode TreeN.zero) (c : TreeN)
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse [v, omegaStep TreeN.zero v c] g U E) :
    U = omegaPrimitiveCutPotential v c (g v) (g (omegaStep TreeN.zero v c)) ∧
      E = (g v + -g (omegaStep TreeN.zero v c)) *
        (g v + -g (omegaStep TreeN.zero v c)) := by
  let C := omegaPrimitiveCutPotential v c (g v) (g (omegaStep TreeN.zero v c))
  have hp : U v = g v := hU.1 v (Or.inl rfl)
  have hc : U (omegaStep TreeN.zero v c) = g (omegaStep TreeN.zero v c) :=
    hU.1 (omegaStep TreeN.zero v c) (Or.inr (Or.inl rfl))
  have hC : C v = g v := omegaPrimitiveCutPotential_trace_parent v c _ _
  have hCc : C (omegaStep TreeN.zero v c) = g (omegaStep TreeN.zero v c) :=
    omegaPrimitiveCutPotential_trace_child v c _ _
  have hdrop : ∀ e : OmegaOrientedEdge TreeN.zero,
      omegaEdgeDrop TreeN.zero U e = omegaEdgeDrop TreeN.zero C e := by
    intro e
    by_cases he : e = (v, c)
    · subst e
      change U v + -U (omegaStep TreeN.zero v c) =
        C v + -C (omegaStep TreeN.zero v c)
      rw [hp, hc, hC, hCc]
    · rw [omegaFiniteFreeResponse_primitiveEdge_exterior_drop v c g U E hU e he,
        omegaPrimitiveCutPotential_noExterior v c _ _ e he]
  constructor
  · funext w
    have hcompat : ∀ {x y : OmegaNode TreeN.zero}, OmegaReach TreeN.zero x y →
        (U x = C x ↔ U y = C y) := by
      intro x y h
      induction h with
      | refl x => exact Iff.rfl
      | forward x d =>
        have hd := hdrop (x, d)
        change U x + -U (omegaStep TreeN.zero x d) =
          C x + -C (omegaStep TreeN.zero x d) at hd
        constructor
        · intro hx
          rw [hx] at hd
          have hn : -U (omegaStep TreeN.zero x d) =
              -C (omegaStep TreeN.zero x d) := CRing.add_left_cancel hd
          have hn' := congrArg (fun q : QStar => -q) hn
          rw [neg_neg, neg_neg] at hn'
          exact hn'
        · intro hx
          rw [hx] at hd
          exact CRing.add_right_cancel hd
      | reverse _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact (hcompat (omega_primitive_connected v w)).mp (hp.trans hC.symm)
  · exact omegaFiniteFreeResponse_primitiveEdge_energy v c g U E hU

end Rootless
end LocalStar
