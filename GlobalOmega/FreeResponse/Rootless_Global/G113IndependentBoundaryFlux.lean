import Rootless_Global.G106IndependentNestedResponse
import Rootless_Global.G76AffineResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Bilinearity of finite primitive cross energy in the test field. -/
theorem omegaFiniteCrossEnergy_add_scaled_right
    (axis : TreeN) (F : List (OmegaOrientedEdge axis))
    (U V W : OmegaNode axis → QStar) (a : QStar) :
    omegaFiniteCrossEnergy axis F U (fun x => V x + a * W x) =
      omegaFiniteCrossEnergy axis F U V +
        a * omegaFiniteCrossEnergy axis F U W := by
  calc
    omegaFiniteCrossEnergy axis F U (fun x => V x + a * W x) =
        omegaFiniteCrossEnergy axis F (fun x => V x + a * W x) U :=
      omegaFiniteCrossEnergy_comm axis F U _
    _ = omegaFiniteCrossEnergy axis F V U +
          a * omegaFiniteCrossEnergy axis F W U :=
      omegaFiniteCrossEnergy_add_scaled_left axis F V W U a
    _ = omegaFiniteCrossEnergy axis F U V +
          a * omegaFiniteCrossEnergy axis F U W := by
      rw [omegaFiniteCrossEnergy_comm axis F V U,
        omegaFiniteCrossEnergy_comm axis F W U]

/-- Main chart-independent lemma: the cross energy of the primitive global
    free minimizer sees only the boundary trace of an arbitrary test field.
    Test fields need not themselves be of globally bounded energy. -/
theorem omegaIndependentHullCross_extension_invariant
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g U : OmegaNode TreeN.zero → QStar) (E : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (X Y : OmegaNode TreeN.zero → QStar)
    (hXY : ∀ v, InL v vs → X v = Y v) :
    omegaFiniteCrossEnergy TreeN.zero (omegaComputedTerminalHullEdges anchor vs) U X =
      omegaFiniteCrossEnergy TreeN.zero (omegaComputedTerminalHullEdges anchor vs) U Y := by
  let D : OmegaNode TreeN.zero → QStar := fun v => X v + -Y v
  have hD : ∀ v, InL v vs → D v = 𝟘 := by
    intro v hv
    change X v + -Y v = 𝟘
    rw [hXY v hv, add_neg_cancel]
  have hOrth := omegaFiniteFreeResponse_computedHull_orthogonal
    anchor vs g U E hU D hD
  have hPoint : (fun v => Y v + (𝟙 : QStar) * D v) = X := by
    funext v
    change Y v + (𝟙 : QStar) * (X v + -Y v) = X v
    rw [one_mul, add_comm (X v) (-Y v), ← add_assoc,
      add_neg_cancel, zero_add]
  have hB := omegaFiniteCrossEnergy_add_scaled_right TreeN.zero
    (omegaComputedTerminalHullEdges anchor vs) U Y D 𝟙
  rw [hPoint, one_mul, hOrth, add_zero] at hB
  exact hB

/-- A boundary functional is defined relationally, avoiding a nonconstructive
    choice of free minimiser or test extension. It lives on terminal traces. -/
def OmegaIndependentBoundaryFlux
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar) (B : QStar) : Prop :=
  ∃ U E W,
    OmegaFiniteFreeResponse vs g U E ∧
    (∀ v, InL v vs → W v = h v) ∧
    B = omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U W

/-- Exists for any finite nonempty terminal set, without chart dependence. -/
theorem omegaIndependentBoundaryFlux_exists
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    ∃ B, OmegaIndependentBoundaryFlux anchor vs g h B := by
  obtain ⟨U, E, hU⟩ := omegaFiniteFreeResponse_exists_independent anchor vs ha g
  refine ⟨omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U h, U, E, h, hU, ?_, rfl⟩
  intro _ _
  rfl

/-- The flux value is unique, independent of the chosen free minimizer and
    independent of the chosen total test-field extension. -/
theorem omegaIndependentBoundaryFlux_unique
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) (B D : QStar)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B)
    (hD : OmegaIndependentBoundaryFlux anchor vs g h D) : B = D := by
  obtain ⟨U, E, W, hU, hW, hBeq⟩ := hB
  obtain ⟨V, M, Z, hV, hZ, hDeq⟩ := hD
  have hUV := (omegaFiniteFreeResponse_unique_independent
    anchor vs ha g U V E M hU hV).1
  have hWZ : ∀ v, InL v vs → W v = Z v := by
    intro v hv
    exact (hW v hv).trans (hZ v hv).symm
  have hExt := omegaIndependentHullCross_extension_invariant
    anchor vs g U E hU W Z hWZ
  rw [hUV] at hExt hBeq
  exact hBeq.trans (hExt.trans hDeq.symm)

/-- Terminal trace congruence: the current is a functional on trace classes. -/
theorem omegaIndependentBoundaryFlux_trace_congr
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (g h k : OmegaNode TreeN.zero → QStar) (B : QStar)
    (hhk : ∀ v, InL v vs → h v = k v)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs g k B := by
  obtain ⟨U, E, W, hU, hW, hBeq⟩ := hB
  refine ⟨U, E, W, hU, ?_, hBeq⟩
  intro v hv
  exact (hW v hv).trans (hhk v hv)

/-- The dual value is itself the primitive finite cross energy of the free
    minimizer against any full test-field whose boundary trace is prescribed. -/
theorem omegaIndependentBoundaryFlux_value
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h U W : OmegaNode TreeN.zero → QStar)
    (E B : QStar)
    (hU : OmegaFiniteFreeResponse vs g U E)
    (hW : ∀ v, InL v vs → W v = h v)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    B = omegaFiniteCrossEnergy TreeN.zero
      (omegaComputedTerminalHullEdges anchor vs) U W := by
  apply omegaIndependentBoundaryFlux_unique anchor vs ha g h B _ hB
  exact ⟨U, E, W, hU, hW, rfl⟩

end Rootless
end LocalStar
