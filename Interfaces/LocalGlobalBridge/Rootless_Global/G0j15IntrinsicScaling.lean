import Rootless_Global.G0j14IntrinsicGaugeCovariance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaScale (axis : TreeN) (k : QStar)
    (U : OmegaNode axis → QStar) : OmegaNode axis → QStar :=
  fun v => k * U v

theorem omegaEdgeDrop_scale (axis : TreeN) (k : QStar)
    (U : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEdgeDrop axis (omegaScale axis k U) e =
      k * omegaEdgeDrop axis U e := by
  unfold omegaEdgeDrop omegaOutFlux omegaScale
  exact (CRing.mul_sub k (U e.1) (U (omegaStep axis e.1 e.2))).symm

theorem omegaEdgeCost_scale (axis : TreeN) (k : QStar)
    (U : OmegaNode axis → QStar) (e : OmegaOrientedEdge axis) :
    omegaEdgeCost axis (omegaScale axis k U) e =
      (k * k) * omegaEdgeCost axis U e := by
  calc
    omegaEdgeCost axis (omegaScale axis k U) e =
        (k * omegaEdgeDrop axis U e) *
          (k * omegaEdgeDrop axis U e) := by
      unfold omegaEdgeCost
      simp only [omegaEdgeDrop_scale]
    _ = (k * k) * omegaEdgeCost axis U e := by
      unfold omegaEdgeCost
      exact mul_mul_mul_comm k (omegaEdgeDrop axis U e) k (omegaEdgeDrop axis U e)

theorem omegaEnergyOn_scale (axis : TreeN) (k : QStar)
    (U : OmegaNode axis → QStar)
    (F : List (OmegaOrientedEdge axis)) :
    omegaEnergyOn axis (omegaScale axis k U) F =
      (k * k) * omegaEnergyOn axis U F := by
  unfold omegaEnergyOn
  calc
    sumL F (omegaEdgeCost axis (omegaScale axis k U)) =
        sumL F (fun e => (k * k) * omegaEdgeCost axis U e) :=
      sumL_congr (fun e _ => omegaEdgeCost_scale axis k U e)
    _ = (k * k) * sumL F (omegaEdgeCost axis U) :=
      sumL_mul_left F (k * k) (omegaEdgeCost axis U)

theorem omegaEnergyBound_scale (axis : TreeN) (k : QStar)
    (U : OmegaNode axis → QStar) (E : QStar)
    (h : omegaEnergyBound axis U E) :
    omegaEnergyBound axis (omegaScale axis k U) ((k * k) * E) := by
  intro F hF
  rw [omegaEnergyOn_scale]
  exact TOField.mul_le_mul_of_nonneg_left (mul_self_nonneg k) (h F hF)

theorem omegaFiniteFreeResponse_scale_nonzero
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E k : QStar)
    (hk : k ≠ 𝟘)
    (h : OmegaFiniteFreeResponse vs g U E) :
    OmegaFiniteFreeResponse vs
      (omegaScale TreeN.zero k g)
      (omegaScale TreeN.zero k U) ((k * k) * E) := by
  obtain ⟨hTrace, hBound, hMin⟩ := h
  refine ⟨?_, omegaEnergyBound_scale TreeN.zero k U E hBound, ?_⟩
  · intro v hv
    change k * U v = k * g v
    rw [hTrace v hv]
  · intro V M hV hM
    have hBackTrace : ∀ v, InL v vs →
        omegaScale TreeN.zero (inv k) V v = g v := by
      intro v hv
      have hVal : V v = k * g v := hV v hv
      change inv k * V v = g v
      rw [hVal, ← mul_assoc, inv_mul_cancel' hk, one_mul]
    have hBackBound : omegaEnergyBound TreeN.zero
        (omegaScale TreeN.zero (inv k) V) ((inv k * inv k) * M) :=
      omegaEnergyBound_scale TreeN.zero (inv k) V M hM
    have hBackMin : E ≤ (inv k * inv k) * M :=
      hMin (omegaScale TreeN.zero (inv k) V) _ hBackTrace hBackBound
    have hScaled := TOField.mul_le_mul_of_nonneg_left (mul_self_nonneg k) hBackMin
    have hCancel : (k * k) * ((inv k * inv k) * M) = M := by
      calc
        (k * k) * ((inv k * inv k) * M) =
            ((k * k) * (inv k * inv k)) * M :=
          (mul_assoc _ _ _).symm
        _ = ((k * inv k) * (k * inv k)) * M := by
          rw [mul_mul_mul_comm k k (inv k) (inv k)]
        _ = ((𝟙 : QStar) * 𝟙) * M := by
          simp only [mul_inv_cancel' hk]
        _ = M := by
          simp only [one_mul]
    rw [hCancel] at hScaled
    exact hScaled

theorem omegaFiniteFreeResponse_scale_zero
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar) :
    OmegaFiniteFreeResponse vs
      (omegaScale TreeN.zero 𝟘 g)
      (omegaScale TreeN.zero 𝟘 U) ((𝟘 * 𝟘) * E) := by
  have hg : omegaScale TreeN.zero 𝟘 g = (fun _ => (𝟘 : QStar)) := by
    funext v
    change (𝟘 : QStar) * g v = 𝟘
    exact zero_mul _
  have hU : omegaScale TreeN.zero 𝟘 U = (fun _ => (𝟘 : QStar)) := by
    funext v
    change (𝟘 : QStar) * U v = 𝟘
    exact zero_mul _
  have hE : ((𝟘 : QStar) * 𝟘) * E = 𝟘 := by
    simp only [zero_mul]
  rw [hg, hU, hE]
  exact omegaFiniteFreeResponse_constant vs 𝟘

theorem omegaFiniteFreeResponse_scale
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E k : QStar)
    (h : OmegaFiniteFreeResponse vs g U E) :
    OmegaFiniteFreeResponse vs
      (omegaScale TreeN.zero k g)
      (omegaScale TreeN.zero k U) ((k * k) * E) := by
  cases decEqK k 𝟘 with
  | isTrue hk =>
      rw [hk]
      exact omegaFiniteFreeResponse_scale_zero vs g U E
  | isFalse hk =>
      exact omegaFiniteFreeResponse_scale_nonzero vs g U E k hk h

theorem omegaFiniteFreeEnergy_scale
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E k : QStar)
    (h : OmegaFiniteFreeEnergy vs g E) :
    OmegaFiniteFreeEnergy vs (omegaScale TreeN.zero k g) ((k * k) * E) := by
  obtain ⟨U, hU⟩ := h
  exact ⟨omegaScale TreeN.zero k U,
    omegaFiniteFreeResponse_scale vs g U E k hU⟩

theorem omegaFiniteFreeEnergy_scale_unique
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) (E F k : QStar)
    (hE : OmegaFiniteFreeEnergy vs g E)
    (hF : OmegaFiniteFreeEnergy vs (omegaScale TreeN.zero k g) F) :
    F = (k * k) * E := by
  exact omegaFiniteFreeEnergy_unique vs (omegaScale TreeN.zero k g)
    F ((k * k) * E) hF (omegaFiniteFreeEnergy_scale vs g E k hE)

theorem omegaFiniteFreeResponse_scale_unique
    (vs : List (OmegaNode TreeN.zero))
    (hne : ∃ v, InL v vs)
    (g U V : OmegaNode TreeN.zero → QStar) (E F k : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hV : OmegaFiniteFreeResponse vs (omegaScale TreeN.zero k g) V F) :
    V = omegaScale TreeN.zero k U ∧ F = (k * k) * E := by
  exact omegaFiniteFreeResponse_unique vs hne (omegaScale TreeN.zero k g)
    V (omegaScale TreeN.zero k U) F ((k * k) * E) hV
      (omegaFiniteFreeResponse_scale vs g U E k hU)

end Rootless
end LocalStar
