import Rootless_Global.G195GeneralAnchoredGreenInverse
import Rootless_Global.G166ConstructiveAnchorSection

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Full reconstruction of a ZERO-ANCHORED trace from its computed DtN
    current coordinates. Repeated terminal entries are removed before
    the Green expansion, using Foundation's existing dedupL. -/
def omegaGreenFromDtNDedup
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    OmegaNode TreeN.zero → QStar := by
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  exact omegaGreenFromDtNCurrents anchor (FTree.dedupL vs)
    ((FTree.mem_dedupL vs anchor).mpr ha) g

/-- Exact inverse on the enumerated terminal trace, including lists with
    duplicates, for traces with anchor value zero. -/
theorem omegaGreenFromDtNDedup_right_inverse_trace
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) (hg : g anchor = 𝟘) :
    ∀ x, InL x vs → omegaGreenFromDtNDedup anchor vs ha g x = g x := by
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  intro x hx
  unfold omegaGreenFromDtNDedup
  exact omegaGreenFromDtNCurrents_right_inverse_trace anchor
    (FTree.dedupL vs) ((FTree.mem_dedupL vs anchor).mpr ha)
    (FTree.nodup_dedupL vs) g hg x
    ((FTree.mem_dedupL vs x).mpr hx)

/-- The same result descends to the actual finite boundary quotient. -/
theorem omegaGreenFromDtNDedup_right_inverse_quotient
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) (hg : g anchor = 𝟘) :
    omegaRelativeBoundaryClass vs (omegaGreenFromDtNDedup anchor vs ha g) =
      omegaRelativeBoundaryClass vs g := by
  apply omegaRelativeBoundary_gauge_sound
  refine ⟨𝟘, ?_⟩
  intro x hx
  rw [omegaGreenFromDtNDedup_right_inverse_trace anchor vs ha g hg x hx,
    add_zero]

/-- A fully defined inverse FROM THE COMPUTED CURRENT of an arbitrary
    boundary trace, with its gauge first normalized. The output does
    not depend on how the original trace was extended off the terminals. -/
def omegaGreenRecoverQuotient
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) : OmegaRelativeBoundary vs :=
  omegaRelativeBoundaryClass vs
    (omegaGreenFromDtNDedup anchor vs ha
      (omegaAnchorNormalizeTrace anchor vs g))

/-- G Λ = identity on the actual finite boundary QUOTIENT, without a
    distinct-terminals premise or a grounded physical node. -/
theorem omegaGreenRecoverQuotient_right_inverse
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g : OmegaNode TreeN.zero → QStar) :
    omegaGreenRecoverQuotient anchor vs ha g =
      omegaRelativeBoundaryClass vs g := by
  have hzero : omegaAnchorNormalizeTrace anchor vs g anchor = 𝟘 := by
    unfold omegaAnchorNormalizeTrace
    rw [memB_true ha, ite_eq_left rfl, add_neg_cancel]
  have hrec := omegaGreenFromDtNDedup_right_inverse_quotient anchor vs ha
    (omegaAnchorNormalizeTrace anchor vs g) hzero
  have hsection := omegaRelativeAnchorSection_right_inverse anchor vs ha
    (omegaRelativeBoundaryClass vs g)
  rw [omegaRelativeAnchorSection_class] at hsection
  exact hrec.trans hsection

/-- Green expansion of arbitrary prescribed NONANCHOR currents; this is
    the left-inverse map Λ G in concrete coordinates, not an assumed
    isomorphism of an unspecified full algebraic dual. -/
def omegaGreenFromCurrentCoordinates
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (J : OmegaNode TreeN.zero → QStar) : OmegaNode TreeN.zero → QStar := by
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  exact omegaGreenFiniteSuperposition anchor
    (omegaGreenChargesBy anchor J (FTree.dedupL vs))

/-- Λ G = identity on the nonanchor current coordinates, for any finite
    terminal enumeration (including duplicates). The compensating anchor
    current is supplied by G191 and conservation of terminal currents. -/
theorem omegaGreenFromCurrentCoordinates_left_inverse
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (J : OmegaNode TreeN.zero → QStar)
    (x : OmegaNode TreeN.zero) (hx : InL x vs) (hxa : x ≠ anchor) :
    omegaIndependentBoundaryCurrentValue anchor vs ha
      (omegaGreenFromCurrentCoordinates anchor vs J)
      (omegaTerminalImpulse x) = J x := by
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  unfold omegaGreenFromCurrentCoordinates
  have hvalid : ∀ t c, InL (t, c)
      (omegaGreenChargesBy anchor J (FTree.dedupL vs)) →
      t ≠ anchor ∧ InL t vs := by
    intro t c h
    have hv := omegaGreenChargesBy_valid anchor J (FTree.dedupL vs) t c h
    exact ⟨hv.1, (FTree.mem_dedupL vs t).mp hv.2⟩
  rw [omegaGreenFiniteSuperposition_nonanchor_current anchor vs ha
    (omegaGreenChargesBy anchor J (FTree.dedupL vs)) hvalid x hxa]
  exact omegaGreenChargesBy_eval_nonanchor anchor J (FTree.dedupL vs)
    (FTree.nodup_dedupL vs) x ((FTree.mem_dedupL vs x).mpr hx) hxa

/-- Currents of the chosen canonical anchor section are the currents of
    the original source: the anchor choice fixes coordinates, not physics. -/
theorem omegaAnchorNormalizeTrace_current_invariant
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (g h : OmegaNode TreeN.zero → QStar) :
    omegaIndependentBoundaryCurrentValue anchor vs ha
        (omegaAnchorNormalizeTrace anchor vs g) h =
      omegaIndependentBoundaryCurrentValue anchor vs ha g h := by
  have hsection := omegaRelativeAnchorSection_right_inverse anchor vs ha
    (omegaRelativeBoundaryClass vs g)
  rw [omegaRelativeAnchorSection_class] at hsection
  have hGauge : OmegaTraceGaugeEq vs
      (omegaAnchorNormalizeTrace anchor vs g) g :=
    omegaRelativeBoundary_class_exact vs _ _ hsection
  exact omegaIndependentBoundaryCurrentValue_gauge anchor vs ha
    (omegaAnchorNormalizeTrace anchor vs g) g h h hGauge
    (omegaTraceGaugeEq_refl vs h)

/-- Constructive inverse as an actual function on the existing Quot
    carrier; extensionality follows from the proven Green reconstruction. -/
def omegaGreenRecoverBoundary
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs) :
    OmegaRelativeBoundary vs → OmegaRelativeBoundary vs :=
  Quot.lift
    (fun g => omegaGreenRecoverQuotient anchor vs ha g)
    (by
      intro g h hg
      rw [omegaGreenRecoverQuotient_right_inverse,
        omegaGreenRecoverQuotient_right_inverse]
      exact omegaRelativeBoundary_gauge_sound vs g h hg)

/-- G Λ = I on the entire finite relative boundary quotient, including
    duplicated terminal lists and the dimension-zero singleton case. -/
theorem omegaGreenRecoverBoundary_eq_id
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x : OmegaRelativeBoundary vs) :
    omegaGreenRecoverBoundary anchor vs ha x = x := by
  induction x using Quot.ind with
  | _ g => exact omegaGreenRecoverQuotient_right_inverse anchor vs ha g

end Rootless
end LocalStar
