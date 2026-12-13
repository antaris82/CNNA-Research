import Rootless_Global.G236FiniteCofiniteSiblingBridge
import Rootless_Global.G299DerivedBalancedCompletion
import Rootless_Global.G330UnconstrainedEnergyNoGo

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-- A nontrivial, *boundary-constrained* variational principle for an actual
    finite/cofinite star embedded in all of Omega.  The infinitely many
    unselected child values are prescribed, so this is not unconstrained
    minimization or a variational theorem for the whole harmonic endspace. -/
theorem omegaFiniteCofiniteSibling_fixedTrace_dirichlet
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (g : OmegaNode TreeN.zero → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      U v = omegaSiblingMean v cs g ∧
      (∀ c, U (omegaStep TreeN.zero v c) =
        if memB c cs then g (omegaStep TreeN.zero v c)
        else omegaSiblingMean v cs g) ∧
      omegaEnergyBound TreeN.zero U (omegaSiblingMeanEnergy v cs g) ∧
      (∀ V M,
        (∀ c, InL c cs → V (omegaStep TreeN.zero v c) =
          g (omegaStep TreeN.zero v c)) →
        (∀ c, ¬ InL c cs → V (omegaStep TreeN.zero v c) =
          omegaSiblingMean v cs g) →
        omegaEnergyBound TreeN.zero V M →
        omegaSiblingMeanEnergy v cs g ≤ M) := by
  obtain ⟨U, hv, hc, hBound, hMin⟩ :=
    omegaFiniteCofiniteSibling_globalBridge v cs hcs hne g
      (omegaSiblingMean v cs g)
  have hEnergy : omegaSiblingMeanEnergy v cs g +
      natCast (countL cs) *
        ((omegaSiblingMean v cs g + -omegaSiblingMean v cs g) *
         (omegaSiblingMean v cs g + -omegaSiblingMean v cs g)) =
      omegaSiblingMeanEnergy v cs g := by
    rw [add_neg_cancel, zero_mul, mul_zero, add_zero]
  refine ⟨U, hv, hc, ?_, ?_⟩
  · rw [← hEnergy]
    exact hBound
  · intro V M hSelected hOther hV
    rw [← hEnergy]
    exact hMin V M hSelected hOther hV

/-- In particular, the actual harmonic multi-sector boundary values define
    a finite-cofinite global Omega Dirichlet problem with a genuine minimizer.
    Its free centre is determined by the selected child traces, not assumed
    to coincide with the original sector potential's root value. -/
theorem omegaBalancedSector_finiteTrace_dirichlet
    (b : TreeN) (z : TreeZ) (label : TreeN)
    (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs) (hne : ∃ c, InL c cs)
    (A : TreeN → QStar) :
    ∃ U : OmegaNode TreeN.zero → QStar,
      U v = omegaSiblingMean v cs
        (omegaBalancedSidePotential (TreeN.succ b) z label A) ∧
      omegaEnergyBound TreeN.zero U
        (omegaSiblingMeanEnergy v cs
          (omegaBalancedSidePotential (TreeN.succ b) z label A)) ∧
      (∀ V M,
        (∀ c, InL c cs → V (omegaStep TreeN.zero v c) =
          omegaBalancedSidePotential (TreeN.succ b) z label A
            (omegaStep TreeN.zero v c)) →
        (∀ c, ¬ InL c cs → V (omegaStep TreeN.zero v c) =
          omegaSiblingMean v cs
            (omegaBalancedSidePotential (TreeN.succ b) z label A)) →
        omegaEnergyBound TreeN.zero V M →
        omegaSiblingMeanEnergy v cs
          (omegaBalancedSidePotential (TreeN.succ b) z label A) ≤ M) := by
  obtain ⟨U, hv, _, hEnergy, hMin⟩ :=
    omegaFiniteCofiniteSibling_fixedTrace_dirichlet v cs hcs hne
      (omegaBalancedSidePotential (TreeN.succ b) z label A)
  exact ⟨U, hv, hEnergy, hMin⟩

end Rootless
end LocalStar
