import Rootless_Global.G140OmegaGaugeFluxRadical

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Relational membership in an Ω gauge class. The definition uses only
Quot.lift and the already proved transitivity/symmetry of terminal gauge. -/
def omegaRelativeGaugeRelatedTo
    (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar) : OmegaRelativeBoundary vs → Prop :=
  Quot.lift
    (fun h => OmegaTraceGaugeEq vs g h)
    (by
      intro h k hhk
      apply propext
      constructor
      · intro hgh
        exact omegaTraceGaugeEq_trans vs g h k hgh hhk
      · intro hgk
        exact omegaTraceGaugeEq_trans vs g k h hgk
          (omegaTraceGaugeEq_symm vs h k hhk))

/-- Equality of relative Ω-potential classes is precisely terminal gauge
equivalence, not merely an implication from gauge relation. -/
theorem omegaRelativeBoundary_class_exact
    (vs : List (OmegaNode TreeN.zero))
    (g h : OmegaNode TreeN.zero → QStar)
    (e : omegaRelativeBoundaryClass vs g = omegaRelativeBoundaryClass vs h) :
    OmegaTraceGaugeEq vs g h := by
  have hRel : omegaRelativeGaugeRelatedTo vs g (omegaRelativeBoundaryClass vs g) :=
    omegaTraceGaugeEq_refl vs g
  rw [e] at hRel
  exact hRel

/-- A *relational*, genuinely quotient-level boundary current.
Constructing a value function or a QStar-linear Dual still requires a
constructive linear structure on the finite quotient and more work. -/
def OmegaRelativeBoundaryFlux
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (x y : OmegaRelativeBoundary vs) (B : QStar) : Prop :=
  ∃ g h, omegaRelativeBoundaryClass vs g = x ∧
    omegaRelativeBoundaryClass vs h = y ∧
    OmegaIndependentBoundaryFlux anchor vs g h B

/-- The primitive global free response gives a dual current value for
every PAIR of genuine quotient classes, without choice of representatives. -/
theorem omegaRelativeBoundaryFlux_exists
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero))
    (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs) :
    ∃ B, OmegaRelativeBoundaryFlux anchor vs x y B := by
  refine Quot.ind
    (β := fun x => ∀ y, ∃ B, OmegaRelativeBoundaryFlux anchor vs x y B)
    ?_ x y
  intro g y
  refine Quot.ind
    (β := fun y => ∃ B,
      OmegaRelativeBoundaryFlux anchor vs (omegaRelativeBoundaryClass vs g) y B)
    ?_ y
  intro h
  obtain ⟨B, hB⟩ := omegaIndependentBoundaryFlux_exists anchor vs ha g h
  exact ⟨B, g, h, rfl, rfl, hB⟩

/-- Any two representative choices produce the same rational current value.
Thus the quotient current relation is single-valued. -/
theorem omegaRelativeBoundaryFlux_unique
    (anchor : OmegaNode TreeN.zero)
    (vs : List (OmegaNode TreeN.zero)) (ha : InL anchor vs)
    (x y : OmegaRelativeBoundary vs) (B D : QStar)
    (hB : OmegaRelativeBoundaryFlux anchor vs x y B)
    (hD : OmegaRelativeBoundaryFlux anchor vs x y D) : B = D := by
  obtain ⟨g, h, hg, hh, hFlux⟩ := hB
  obtain ⟨g', h', hg', hh', hFlux'⟩ := hD
  have hG : OmegaTraceGaugeEq vs g g' :=
    omegaRelativeBoundary_class_exact vs g g' (hg.trans hg'.symm)
  have hH : OmegaTraceGaugeEq vs h h' :=
    omegaRelativeBoundary_class_exact vs h h' (hh.trans hh'.symm)
  have hRep := omegaRelativeBoundary_flux_representative_invariant
    anchor vs ha g g' h h' B hG hH hFlux
  exact omegaIndependentBoundaryFlux_unique anchor vs ha g' h' B D hRep hFlux'

end Rootless
end LocalStar
