import Rootless_Global.G123DualRadicalCharacterization

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def OmegaTraceGaugeEq
    (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar) : Prop :=
  ∃ a : QStar, ∀ v, InL v vs → g v = h v + a

theorem omegaTraceGaugeEq_refl
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaTraceGaugeEq vs g g := by
  refine ⟨𝟘, ?_⟩
  intro v _
  rw [add_zero]

theorem omegaTraceGaugeEq_symm
    (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar)
    (hgh : OmegaTraceGaugeEq vs g h) :
    OmegaTraceGaugeEq vs h g := by
  obtain ⟨a, ha⟩ := hgh
  refine ⟨-a, ?_⟩
  intro v hv
  have hx := congrArg (fun q : QStar => q + -a) (ha v hv)
  rw [add_assoc, add_neg_cancel, add_zero] at hx
  exact hx.symm

theorem omegaTraceGaugeEq_trans
    (vs : List (OmegaNode TreeN.zero))
    (g h k : OmegaNode TreeN.zero → QStar)
    (hgh : OmegaTraceGaugeEq vs g h)
    (hhk : OmegaTraceGaugeEq vs h k) :
    OmegaTraceGaugeEq vs g k := by
  obtain ⟨a, ha⟩ := hgh
  obtain ⟨b, hb⟩ := hhk
  refine ⟨b + a, ?_⟩
  intro v hv
  calc
    g v = h v + a := ha v hv
    _ = (k v + b) + a := congrArg (fun q : QStar => q + a) (hb v hv)
    _ = k v + (b + a) := add_assoc _ _ _

theorem omegaIndependentFlux_sourceGauge_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g k h : OmegaNode TreeN.zero → QStar)
    (B : QStar)
    (hgk : OmegaTraceGaugeEq vs g k)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs k h B := by
  obtain ⟨a, hrel⟩ := hgk
  have hs : OmegaIndependentBoundaryFlux anchor vs
      (omegaAddConstant TreeN.zero k a) h B :=
    omegaIndependentFlux_source_trace_congr anchor vs g
      (omegaAddConstant TreeN.zero k a) h B
      (by
        intro v hv
        change g v = k v + a
        exact hrel v hv) hB
  have hb := omegaIndependentFlux_source_gauge anchor vs ha
    (omegaAddConstant TreeN.zero k a) h (-a) B hs
  have heq : omegaAddConstant TreeN.zero
      (omegaAddConstant TreeN.zero k a) (-a) = k := by
    funext v
    change (k v + a) + -a = k v
    rw [add_assoc, add_neg_cancel, add_zero]
  rw [heq] at hb
  exact hb

theorem omegaIndependentFlux_testGauge_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g h k : OmegaNode TreeN.zero → QStar)
    (B : QStar)
    (hhk : OmegaTraceGaugeEq vs h k)
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs g k B := by
  obtain ⟨a, hrel⟩ := hhk
  have hs : OmegaIndependentBoundaryFlux anchor vs g
      (omegaAddConstant TreeN.zero k a) B :=
    omegaIndependentBoundaryFlux_trace_congr anchor vs g h
      (omegaAddConstant TreeN.zero k a) B
      (by
        intro v hv
        change h v = k v + a
        exact hrel v hv) hB
  have hb := omegaIndependentFlux_test_gauge anchor vs ha g
    (omegaAddConstant TreeN.zero k a) (-a) B hs
  have heq : omegaAddConstant TreeN.zero
      (omegaAddConstant TreeN.zero k a) (-a) = k := by
    funext v
    change (k v + a) + -a = k v
    rw [add_assoc, add_neg_cancel, add_zero]
  rw [heq] at hb
  exact hb

theorem omegaIndependentFlux_biGauge_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (g g' h h' : OmegaNode TreeN.zero → QStar)
    (B : QStar)
    (hg : OmegaTraceGaugeEq vs g g')
    (hh : OmegaTraceGaugeEq vs h h')
    (hB : OmegaIndependentBoundaryFlux anchor vs g h B) :
    OmegaIndependentBoundaryFlux anchor vs g' h' B := by
  exact omegaIndependentFlux_testGauge_trace anchor vs ha g' h h' B hh
    (omegaIndependentFlux_sourceGauge_trace anchor vs ha g g' h B hg hB)

end Rootless
end LocalStar
