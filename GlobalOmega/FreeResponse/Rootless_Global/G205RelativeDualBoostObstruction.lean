import Rootless_Global.G198RepresentedDualAlgebra
import Rootless_Global.G155ResponseScaling

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaRelativeResponseFunctional_scale_source
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x z : OmegaRelativeBoundary vs) (s : QStar) :
    omegaRelativeResponseFunctional anchor vs ha (omegaRelativeScale vs s x) z =
      s * omegaRelativeResponseFunctional anchor vs ha x z := by
  have h := omegaRelativeDtNValue_linear_source anchor vs ha
    (omegaRelativeZero vs) x z s
  have hleft : omegaRelativeAdd vs (omegaRelativeZero vs)
      (omegaRelativeScale vs s x) = omegaRelativeScale vs s x := by
    rw [omegaRelativeAdd_comm, omegaRelativeAdd_zero]
  rw [hleft] at h
  change omegaRelativeResponseFunctional anchor vs ha (omegaRelativeScale vs s x) z =
    omegaRelativeResponseFunctional anchor vs ha (omegaRelativeZero vs) z +
      s * omegaRelativeResponseFunctional anchor vs ha x z at h
  rw [omegaRelativeResponseFunctional_zero, zero_add] at h
  exact h

theorem omegaRelativeResponseFunctional_scale_test
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x z : OmegaRelativeBoundary vs) (s : QStar) :
    omegaRelativeResponseFunctional anchor vs ha x (omegaRelativeScale vs s z) =
      s * omegaRelativeResponseFunctional anchor vs ha x z := by
  change omegaRelativeDtNValue anchor vs ha x (omegaRelativeScale vs s z) =
    s * omegaRelativeDtNValue anchor vs ha x z
  rw [omegaRelativeDtNValue_symmetric anchor vs ha x (omegaRelativeScale vs s z),
    omegaRelativeDtNValue_symmetric anchor vs ha x z]
  exact omegaRelativeResponseFunctional_scale_source anchor vs ha z x s

theorem omegaRelativeResponseFunctional_opposite_scale
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x z : OmegaRelativeBoundary vs) (s : QStar) (hs : s ≠ 𝟘) :
    omegaRelativeResponseFunctional anchor vs ha (omegaRelativeScale vs s x)
        (omegaRelativeScale vs (inv s) z) =
      omegaRelativeResponseFunctional anchor vs ha x z := by
  rw [omegaRelativeResponseFunctional_scale_source,
    omegaRelativeResponseFunctional_scale_test, ← mul_assoc,
    LocalStar.mul_inv_self hs, one_mul]

theorem omegaRelativeResponseFunctional_inverse_boost_graph_iff
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x : OmegaRelativeBoundary vs) (hx : x ≠ omegaRelativeZero vs)
    (s : QStar) (hs : s ≠ 𝟘) :
    (∀ z, omegaRelativeResponseFunctional anchor vs ha (omegaRelativeScale vs s x) z =
      inv s * omegaRelativeResponseFunctional anchor vs ha x z) ↔ s * s = 𝟙 := by
  constructor
  · intro h
    have hxx := h x
    rw [omegaRelativeResponseFunctional_scale_source] at hxx
    have hB0 : omegaRelativeResponseFunctional anchor vs ha x x ≠ 𝟘 := by
      intro he
      apply hx
      exact (omegaRelativeDtNValue_diag_zero_iff anchor vs ha x).mp he
    have hh := (omegaInverseScale_eq_iff_square s
      (omegaRelativeResponseFunctional anchor vs ha x x) hs).mp hxx.symm
    have hc : omegaRelativeResponseFunctional anchor vs ha x x * (s * s) =
        omegaRelativeResponseFunctional anchor vs ha x x * 𝟙 := by
      rw [mul_comm, hh, mul_one]
    exact TField.mul_left_cancel' hB0 hc
  · intro h z
    rw [omegaRelativeResponseFunctional_scale_source]
    have hh : (s * s) * omegaRelativeResponseFunctional anchor vs ha x z =
        omegaRelativeResponseFunctional anchor vs ha x z := by
      rw [h, one_mul]
    exact ((omegaInverseScale_eq_iff_square s
      (omegaRelativeResponseFunctional anchor vs ha x z) hs).mpr hh).symm

theorem omegaTwoSquared_ne_one :
    ((𝟙 + 𝟙 : QStar) * (𝟙 + 𝟙)) ≠ 𝟙 := by
  have h1 : (𝟙 : QStar) < 𝟙 + 𝟙 := lt_add_of_pos_right zero_lt_one
  have h2 : (𝟘 : QStar) < 𝟙 + 𝟙 := lt_trans zero_lt_one h1
  have h3 : (𝟙 + 𝟙 : QStar) < (𝟙 + 𝟙) + (𝟙 + 𝟙) := lt_add_of_pos_right h2
  have hne : (𝟙 : QStar) ≠ (𝟙 + 𝟙) + (𝟙 + 𝟙) := ne_of_lt (lt_trans h1 h3)
  intro h
  rw [LocalStar.two_mul'] at h
  exact hne h.symm

theorem omegaPairImpulse_relative_ne_zero
    (a t : OmegaNode TreeN.zero) (hne : a ≠ t) :
    omegaRelativeBoundaryClass [a,t] (omegaTerminalImpulse t) ≠
      omegaRelativeZero [a,t] := by
  intro he
  have hz := (omegaRelativeDtNValue_diag_zero_iff a [a,t] (Or.inl rfl)
    (omegaRelativeBoundaryClass [a,t] (omegaTerminalImpulse t))).mpr he
  have hp := omegaFiniteDtNMatrix_positive a [a,t] (Or.inl rfl) t a
    (Or.inr (Or.inl rfl)) (Or.inl rfl) (Ne.symm hne)
  change omegaFiniteDtNMatrix a [a,t] (Or.inl rfl) t t = 𝟘 at hz
  exact LocalStar.ne_zero_of_pos hp hz

theorem omegaPairImpulse_inverse_double_not_response
    (a t : OmegaNode TreeN.zero) (hne : a ≠ t) :
    ¬ (∀ z,
      omegaRelativeResponseFunctional a [a,t] (Or.inl rfl)
        (omegaRelativeScale [a,t] (𝟙 + 𝟙)
          (omegaRelativeBoundaryClass [a,t] (omegaTerminalImpulse t))) z =
      inv (𝟙 + 𝟙) * omegaRelativeResponseFunctional a [a,t] (Or.inl rfl)
        (omegaRelativeBoundaryClass [a,t] (omegaTerminalImpulse t)) z) := by
  intro h
  have hsq := (omegaRelativeResponseFunctional_inverse_boost_graph_iff a [a,t] (Or.inl rfl)
    (omegaRelativeBoundaryClass [a,t] (omegaTerminalImpulse t))
    (omegaPairImpulse_relative_ne_zero a t hne) (𝟙 + 𝟙) LocalStar.two_ne_zero').mp h
  exact omegaTwoSquared_ne_one hsq

end Rootless
end LocalStar
