import Rootless_Global.G150OmegaRelativeFluxBilinear
import Rootless_Global.G123DualRadicalCharacterization

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaIndependentFlux_separates_gauge
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (g h : OmegaNode TreeN.zero → QStar)
    (heq : ∀ k B, OmegaIndependentBoundaryFlux anchor vs g k B →
      OmegaIndependentBoundaryFlux anchor vs h k B) :
    OmegaTraceGaugeEq vs g h := by
  let d : OmegaNode TreeN.zero → QStar := fun v => g v + (-𝟙) * h v
  obtain ⟨B, hB⟩ := omegaIndependentBoundaryFlux_exists anchor vs ha g d
  have hH : OmegaIndependentBoundaryFlux anchor vs h d B := heq d B hB
  have hD := omegaIndependentFlux_linear_source anchor vs ha g h d (-𝟙) B B hB hH
  have hZero : B + (-𝟙) * B = 𝟘 := by rw [neg_mul, one_mul, add_neg_cancel]
  rw [hZero] at hD
  change OmegaIndependentBoundaryFlux anchor vs d d 𝟘 at hD
  have hConst := omegaIndependentFlux_zero_diagonal_constant_trace anchor vs ha d hD
  refine ⟨d anchor, ?_⟩
  intro v hv
  have hd : g v + -h v = d anchor := by
    have hhval := hConst v hv
    change g v + (-𝟙) * h v = d anchor at hhval
    rw [neg_mul, one_mul] at hhval
    exact hhval
  calc
    g v = (g v + -h v) + h v := (LocalStar.sub_add_cancel' (g v) (h v)).symm
    _ = d anchor + h v := congrArg (fun q : QStar => q + h v) hd
    _ = h v + d anchor := add_comm _ _

theorem omegaRelativeFlux_separates_classes
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (x y : OmegaRelativeBoundary vs)
    (heq : ∀ z B, OmegaRelativeBoundaryFlux anchor vs x z B →
      OmegaRelativeBoundaryFlux anchor vs y z B) : x = y := by
  induction x using Quot.ind with
  | _ g =>
    induction y using Quot.ind with
    | _ h =>
      change omegaRelativeBoundaryClass vs g = omegaRelativeBoundaryClass vs h
      apply omegaRelativeBoundary_gauge_sound
      apply omegaIndependentFlux_separates_gauge anchor vs ha g h
      intro k B hk
      have hg : OmegaRelativeBoundaryFlux anchor vs (omegaRelativeBoundaryClass vs g)
          (omegaRelativeBoundaryClass vs k) B := ⟨g, k, rfl, rfl, hk⟩
      have hh := heq (omegaRelativeBoundaryClass vs k) B hg
      obtain ⟨h', k', hh', hk', hf⟩ := hh
      have hgh : OmegaTraceGaugeEq vs h' h := omegaRelativeBoundary_class_exact vs h' h hh'
      have hgk : OmegaTraceGaugeEq vs k' k := omegaRelativeBoundary_class_exact vs k' k hk'
      have hs := omegaIndependentFlux_sourceGauge_trace anchor vs ha h' h k' B hgh hf
      exact omegaIndependentFlux_testGauge_trace anchor vs ha h k' k B hgk hs


theorem omegaRelativeFlux_zero_diagonal_iff
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (x : OmegaRelativeBoundary vs) :
    OmegaRelativeBoundaryFlux anchor vs x x 𝟘 ↔ x = omegaRelativeZero vs := by
  constructor
  · intro hFlux
    obtain ⟨g, h, hg, hh, hgh⟩ := hFlux
    have hGauge : OmegaTraceGaugeEq vs h g :=
      omegaRelativeBoundary_class_exact vs h g (hh.trans hg.symm)
    have hSelf := omegaIndependentFlux_testGauge_trace anchor vs ha g h g 𝟘 hGauge hgh
    have hConst := omegaIndependentFlux_zero_diagonal_constant_trace anchor vs ha g hSelf
    rw [← hg]
    unfold omegaRelativeZero
    apply omegaRelativeBoundary_gauge_sound
    refine ⟨g anchor, ?_⟩
    intro v hv
    change g v = 𝟘 + g anchor
    rw [zero_add]
    exact hConst v hv
  · intro hx
    rw [hx]
    unfold omegaRelativeZero
    refine ⟨(fun _ => 𝟘), (fun _ => 𝟘), rfl, rfl, ?_⟩
    exact omegaIndependentFlux_constant_source_zero anchor vs ha
      (fun _ => 𝟘) (fun _ => 𝟘) 𝟘 (fun _ _ => rfl)

theorem omegaRelativeFlux_class_equality_iff
    (anchor : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs) (x y : OmegaRelativeBoundary vs) :
    x = y ↔ ∀ z B, OmegaRelativeBoundaryFlux anchor vs x z B ↔
      OmegaRelativeBoundaryFlux anchor vs y z B := by
  constructor
  · intro he
    rw [he]
    intro z B
    rfl
  · intro he
    exact omegaRelativeFlux_separates_classes anchor vs ha x y
      (fun z B hB => (he z B).mp hB)

end Rootless
end LocalStar
