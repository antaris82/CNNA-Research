import Rootless_Global.G167FiniteDtNMatrixRelation

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaTerminalImpulse_self (v : OmegaNode TreeN.zero) :
    omegaTerminalImpulse v v = 𝟙 := by
  unfold omegaTerminalImpulse
  rw [ite_eq_left rfl]

theorem omegaTerminalImpulse_other
    (v w : OmegaNode TreeN.zero) (h : w ≠ v) :
    omegaTerminalImpulse v w = 𝟘 := by
  unfold omegaTerminalImpulse
  rw [ite_eq_right h]

theorem omegaFiniteDtNMatrixSpec_diag_zero_iff
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (M : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hM : OmegaFiniteDtNMatrixSpec anchor vs M)
    (v : OmegaNode TreeN.zero) (hv : InL v vs) :
    M v v = 𝟘 ↔
      omegaRelativeBoundaryClass vs (omegaTerminalImpulse v) =
        omegaRelativeZero vs := by
  have hPair := hM v hv v hv
  constructor
  · intro hZero
    rw [hZero] at hPair
    exact (omegaRelativeFlux_zero_diagonal_iff anchor vs ha _).mp hPair
  · intro hZero
    have hPair0 :=
      (omegaRelativeFlux_zero_diagonal_iff anchor vs ha _).mpr hZero
    exact omegaRelativeBoundaryFlux_unique anchor vs ha _ _
      (M v v) 𝟘 hPair hPair0

theorem omegaFiniteDtNMatrixSpec_diag_positive
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (M : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hM : OmegaFiniteDtNMatrixSpec anchor vs M)
    (v w : OmegaNode TreeN.zero)
    (hv : InL v vs) (hw : InL w vs) (hvw : v ≠ w) :
    𝟘 < M v v := by
  apply TOField.lt_of_le_of_ne
    (omegaFiniteDtNMatrixSpec_diagonal_nonneg anchor vs ha M hM v hv)
  intro hZero
  have hClass :=
    (omegaFiniteDtNMatrixSpec_diag_zero_iff anchor vs ha M hM v hv).mp
      hZero.symm
  have hGauge : OmegaTraceGaugeEq vs (omegaTerminalImpulse v)
      (fun _ => 𝟘) := by
    apply omegaRelativeBoundary_class_exact vs
      (omegaTerminalImpulse v) (fun _ => 𝟘)
    exact hClass
  obtain ⟨a, hA⟩ := hGauge
  have hVa := hA v hv
  have hWa := hA w hw
  rw [omegaTerminalImpulse_self, zero_add] at hVa
  rw [omegaTerminalImpulse_other v w (Ne.symm hvw), zero_add] at hWa
  have hContr : (𝟘 : QStar) = 𝟙 := hWa.trans hVa.symm
  exact TField.zero_ne_one hContr

theorem omegaFiniteDtNMatrixSpec_singleton_zero
    (v : OmegaNode TreeN.zero)
    (M : OmegaNode TreeN.zero → OmegaNode TreeN.zero → QStar)
    (hM : OmegaFiniteDtNMatrixSpec v [v] M) :
    M v v = 𝟘 := by
  have hGauge : OmegaTraceGaugeEq [v] (omegaTerminalImpulse v)
      (fun _ => 𝟘) := by
    refine ⟨𝟙, ?_⟩
    intro w hw
    cases hw with
    | inl h =>
        rw [h]
        rw [omegaTerminalImpulse_self, zero_add]
    | inr h => exact False.elim h
  have hClass : omegaRelativeBoundaryClass [v] (omegaTerminalImpulse v) =
      omegaRelativeZero [v] := by
    unfold omegaRelativeZero
    exact omegaRelativeBoundary_gauge_sound _ _ _ hGauge
  exact (omegaFiniteDtNMatrixSpec_diag_zero_iff v [v]
    (Or.inl rfl) M hM v (Or.inl rfl)).mpr hClass

end Rootless
end LocalStar
