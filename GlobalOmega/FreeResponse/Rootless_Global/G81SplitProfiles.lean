import Rootless_Global.G76AffineResponse
import Rootless_Global.G71AffineEnergyPositivity
import Rootless_Global.G57TheveninParallelProfiles

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaSplitAffineResponses_positiveEnergy
    (w v : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g0 g1 U0 U1 : OmegaNode TreeN.zero → QStar) (E0 E1 : QStar)
    (h0 : OmegaFiniteFreeResponse (w :: vs) g0 U0 E0)
    (h1 : OmegaFiniteFreeResponse (w :: vs) g1 U1 E1)
    (hv : InL v vs) (hw1 : g1 w = 𝟙) (hv0 : g1 v = 𝟘) :
    𝟘 < E1 ∧
      ∀ t : QStar,
        OmegaFiniteFreeResponse (w :: vs) (fun x => g0 x + t * g1 x)
          (fun x => U0 x + t * U1 x)
          (E0 + (t + t) * omegaFiniteCrossEnergy TreeN.zero
            (omegaComputedTerminalHullEdges w (w :: vs)) U0 U1 + (t * t) * E1) := by
  constructor
  · exact omegaFiniteFreeResponse_energy_pos_of_unit_data (w :: vs) g1 U1 E1 h1
      w v (Or.inl rfl) (Or.inr hv) hw1 hv0
  · intro t
    exact omegaFiniteFreeResponse_affine_computedHull w (w :: vs)
      g0 g1 U0 U1 E0 E1 t h0 h1

theorem omegaSplitAffineResponses_trace
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g g0 g1 U0 U1 : OmegaNode TreeN.zero → QStar) (E0 E1 t : QStar)
    (h0 : OmegaFiniteFreeResponse (w :: vs) g0 U0 E0)
    (h1 : OmegaFiniteFreeResponse (w :: vs) g1 U1 E1)
    (hw0 : g0 w = 𝟘) (hw1 : g1 w = 𝟙)
    (hvs0 : ∀ x, InL x vs → g0 x = g x)
    (hvs1 : ∀ x, InL x vs → g1 x = 𝟘) :
    (U0 w + t * U1 w = t) ∧
      ∀ x, InL x vs → U0 x + t * U1 x = g x := by
  constructor
  · have hu0 : U0 w = 𝟘 := (h0.1 w (Or.inl rfl)).trans hw0
    have hu1 : U1 w = 𝟙 := (h1.1 w (Or.inl rfl)).trans hw1
    rw [hu0, hu1, mul_one, zero_add]
  · intro x hx
    have hu0 : U0 x = g x := (h0.1 x (Or.inr hx)).trans (hvs0 x hx)
    have hu1 : U1 x = 𝟘 := (h1.1 x (Or.inr hx)).trans (hvs1 x hx)
    rw [hu0, hu1, mul_zero, add_zero]

def omegaAffineEnergyProfile (E0 E1 X : QStar) : OmegaTheveninProfile :=
  let source := -(inv E1 * X)
  { conductance := E1
    source := source
    residual := E0 + -(E1 * ((𝟘 + -source) * (𝟘 + -source))) }

theorem omegaAffineEnergyProfile_conductance (E0 E1 X : QStar) :
    (omegaAffineEnergyProfile E0 E1 X).conductance = E1 := rfl

theorem omegaAffineEnergyProfile_source_balance (E0 E1 X : QStar)
    (hne : E1 ≠ 𝟘) :
    E1 * (𝟘 + -(omegaAffineEnergyProfile E0 E1 X).source) = X := by
  change E1 * (𝟘 + -(-(inv E1 * X))) = X
  rw [zero_add, neg_neg, ← mul_assoc, LocalStar.mul_inv_self hne, one_mul]

theorem omegaAffineEnergyProfile_energy (E0 E1 X t : QStar)
    (hne : E1 ≠ 𝟘) :
    omegaTheveninEnergy (omegaAffineEnergyProfile E0 E1 X) t =
      E0 + (t + t) * X + (t * t) * E1 := by
  let s := (omegaAffineEnergyProfile E0 E1 X).source
  let base := E1 * ((𝟘 + -s) * (𝟘 + -s))
  have hs : E1 * (𝟘 + -s) = X :=
    omegaAffineEnergyProfile_source_balance E0 E1 X hne
  have hshift := omegaWeightedSquareShift E1 s 𝟘 t
  rw [neg_zero, add_zero, hs] at hshift
  change E1 * ((t + -s) * (t + -s)) =
    base + E1 * (t * t) + (𝟙 + 𝟙) * (t * X) at hshift
  change (E0 + -base) + E1 * ((t + -s) * (t + -s)) = _
  rw [hshift, add_assoc base (E1 * (t * t)) ((𝟙 + 𝟙) * (t * X))]
  have hc (z : QStar) : (E0 + -base) + (base + z) = E0 + z := by
    rw [add_assoc E0 (-base), ← add_assoc (-base) base z, neg_add_cancel, zero_add]
  rw [hc, add_comm (E1 * (t * t)), mul_comm E1 (t * t),
    ← mul_assoc (𝟙 + 𝟙) t X, LocalStar.two_mul', ← add_assoc]

theorem omegaFiniteFreeResponse_affine_thevenin
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g0 g1 U0 U1 : OmegaNode TreeN.zero → QStar) (E0 E1 t : QStar)
    (h0 : OmegaFiniteFreeResponse vs g0 U0 E0)
    (h1 : OmegaFiniteFreeResponse vs g1 U1 E1) (hne : E1 ≠ 𝟘) :
    OmegaFiniteFreeResponse vs (fun x => g0 x + t * g1 x)
      (fun x => U0 x + t * U1 x)
      (omegaTheveninEnergy
        (omegaAffineEnergyProfile E0 E1
          (omegaFiniteCrossEnergy TreeN.zero
            (omegaComputedTerminalHullEdges anchor vs) U0 U1)) t) := by
  rw [omegaAffineEnergyProfile_energy E0 E1
    (omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U0 U1) t hne]
  exact omegaFiniteFreeResponse_affine_computedHull anchor vs
    g0 g1 U0 U1 E0 E1 t h0 h1

theorem omegaAffineEnergyProfile_residual_nonneg
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g0 g1 U0 U1 : OmegaNode TreeN.zero → QStar) (E0 E1 : QStar)
    (h0 : OmegaFiniteFreeResponse vs g0 U0 E0)
    (h1 : OmegaFiniteFreeResponse vs g1 U1 E1) (hne : E1 ≠ 𝟘) :
    𝟘 ≤ (omegaAffineEnergyProfile E0 E1
      (omegaFiniteCrossEnergy TreeN.zero
        (omegaComputedTerminalHullEdges anchor vs) U0 U1)).residual := by
  let P := omegaAffineEnergyProfile E0 E1
    (omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U0 U1)
  have h := omegaFiniteFreeResponse_affine_thevenin anchor vs
    g0 g1 U0 U1 E0 E1 P.source h0 h1 hne
  change OmegaFiniteFreeResponse vs (fun x => g0 x + P.source * g1 x)
    (fun x => U0 x + P.source * U1 x) (omegaTheveninEnergy P P.source) at h
  have hn := omegaEnergyBound_nonneg TreeN.zero
    (fun x => U0 x + P.source * U1 x) (omegaTheveninEnergy P P.source) h.2.1
  unfold omegaTheveninEnergy at hn
  rw [add_neg_cancel, zero_mul, mul_zero, add_zero] at hn
  exact hn

end Rootless
end LocalStar
