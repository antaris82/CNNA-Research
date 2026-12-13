import Rootless_Global.G70FiniteOrthogonality
import Rootless_Global.G53PrimitiveFiniteHullVariationalEquivalence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaQuadratic_stationary_zero (X Y : QStar)
    (hY : 𝟘 ≤ Y)
    (hmin : ∀ t : QStar, 𝟘 ≤ (t + t) * X + (t * t) * Y) :
    X = 𝟘 := by
  let k : QStar := 𝟙 + Y
  have hkpos : (𝟘 : QStar) < k := by
    change (𝟘 : QStar) < 𝟙 + Y
    have h := TOField.add_lt_add_of_lt_of_le
      (TOField.zero_lt_one (K := QStar)) hY
    rw [zero_add] at h
    exact h
  have hkne : k ≠ 𝟘 := LocalStar.ne_zero_of_pos hkpos
  let t : QStar := -X * inv k
  have htk : t * k = -X := by
    change (-X * inv k) * k = -X
    rw [mul_assoc, LocalStar.inv_mul_self hkne, mul_one]
  have hYk : Y ≤ k := by
    change Y ≤ 𝟙 + Y
    have h := TOField.add_le_add_right Y (TOField.zero_le_one (K := QStar))
    rw [zero_add] at h
    exact h
  have hbound : (t * t) * Y ≤ (t * t) * k :=
    TOField.mul_le_mul_of_nonneg_left (LocalStar.mul_self_nonneg t) hYk
  have hupper : (t + t) * X + (t * t) * Y ≤
      (t + t) * X + (t * t) * k :=
    TOField.add_le_add_left ((t + t) * X) hbound
  have hidentity : (t + t) * X + (t * t) * k = t * X := by
    rw [right_distrib, mul_assoc t t k, htk, mul_neg,
      add_assoc, add_neg_cancel, add_zero]
  have htx : 𝟘 ≤ t * X := by
    have h := TOField.le_trans (hmin t) hupper
    rw [hidentity] at h
    exact h
  have hmul : (X * inv k) * X = inv k * (X * X) := by
    rw [mul_comm X (inv k), mul_assoc]
  have htxeq : t * X = -(inv k * (X * X)) := by
    change (-X * inv k) * X = -(inv k * (X * X))
    rw [neg_mul, neg_mul, hmul]
  cases LocalStar.decEqK X 𝟘 with
  | isTrue hX => exact hX
  | isFalse hX =>
    have hsq : (𝟘 : QStar) < X * X := LocalStar.mul_self_pos hX
    have hpos : (𝟘 : QStar) < inv k * (X * X) :=
      TOField.mul_pos (TOField.inv_pos hkpos) hsq
    have hneg : -(inv k * (X * X)) < (𝟘 : QStar) := by
      have h := TOField.neg_lt_neg hpos
      rw [neg_zero] at h
      exact h
    rw [htxeq] at htx
    exact (TOField.not_lt_of_le htx hneg).elim

theorem omegaFiniteDirichletLeast_orthogonal
    (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U W : OmegaNode axis → QStar)
    (hU : omegaFiniteDirichletLeast axis F B g U)
    (hW : ∀ v, B v → W v = 𝟘) :
    omegaFiniteCrossEnergy axis F U W = 𝟘 := by
  apply omegaQuadratic_stationary_zero
    (omegaFiniteCrossEnergy axis F U W) (omegaEnergyOn axis W F)
    (omegaEnergyOn_nonneg axis W F)
  intro t
  have htrace : ∀ v, B v → U v + t * W v = g v := by
    intro v hv
    rw [hW v hv, mul_zero, add_zero, hU.1 v hv]
  have hh := hU.2 (fun v => U v + t * W v) htrace
  rw [omegaEnergyOn_add_scaled, add_assoc] at hh
  have hh' : omegaEnergyOn axis U F + 𝟘 ≤
      omegaEnergyOn axis U F +
        ((t + t) * omegaFiniteCrossEnergy axis F U W +
          (t * t) * omegaEnergyOn axis W F) := by
    rw [add_zero]
    exact hh
  exact TOField.le_of_add_le_add_left hh'

theorem omegaFiniteDirichletLeast_iff_orthogonal
    (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop) (g U : OmegaNode axis → QStar) :
    omegaFiniteDirichletLeast axis F B g U ↔
      (∀ v, B v → U v = g v) ∧
        ∀ W, (∀ v, B v → W v = 𝟘) → omegaFiniteCrossEnergy axis F U W = 𝟘 := by
  constructor
  · intro h
    exact ⟨h.1, fun W hW => omegaFiniteDirichletLeast_orthogonal axis F B g U W h hW⟩
  · intro h
    exact omegaFiniteDirichletLeast_of_orthogonal axis F B g U h.1 h.2

theorem omegaFiniteFreeResponse_computedHull_finiteLeast
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E) :
    omegaFiniteDirichletLeast TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) (fun v => InL v vs) g U := by
  constructor
  · exact hU.1
  · intro V hV
    let F := omegaComputedTerminalHullEdges anchor vs
    let W := omegaFiniteCutTruncation anchor F V
    have htrace : ∀ v, InL v vs → W v = g v := by
      intro v hv
      exact (omegaComputedTerminalHull_trace_preserved anchor vs V v hv).trans (hV v hv)
    have hbound : omegaEnergyBound TreeN.zero W (omegaEnergyOn TreeN.zero V F) :=
      omegaFiniteCutTruncation_globalBound anchor F
        (omegaComputedTerminalHullEdges_nodup anchor vs) V
    have hmin := hU.2.2 W (omegaEnergyOn TreeN.zero V F) htrace hbound
    have henergy := omegaFreeResponse_computedHull_saturates anchor vs g U E hU
    change omegaEnergyOn TreeN.zero U F = E at henergy
    rw [henergy]
    exact hmin

theorem omegaFiniteFreeResponse_computedHull_orthogonal
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (W : OmegaNode TreeN.zero → QStar)
    (hW : ∀ v, InL v vs → W v = 𝟘) :
    omegaFiniteCrossEnergy TreeN.zero (omegaComputedTerminalHullEdges anchor vs) U W = 𝟘 :=
  omegaFiniteDirichletLeast_orthogonal TreeN.zero
    (omegaComputedTerminalHullEdges anchor vs) (fun v => InL v vs) g U W
    (omegaFiniteFreeResponse_computedHull_finiteLeast anchor vs g U E hU) hW

end Rootless
end LocalStar
