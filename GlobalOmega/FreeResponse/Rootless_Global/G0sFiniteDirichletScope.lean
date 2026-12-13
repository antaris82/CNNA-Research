import Rootless_Global.G0rFiniteEnergyLists

open ListOps

namespace LocalStar
namespace Rootless

/-- Finite Dirichlet minimization on actual primitive Ω-edges. The terminal
predicate selects Ω-vertices; no global energy bound or effective DtN is
part of this definition. -/
def omegaFiniteDirichletLeast (axis : TreeN)
    (F : List (OmegaOrientedEdge axis))
    (B : OmegaNode axis → Prop)
    (data U : OmegaNode axis → QStar) : Prop :=
  (∀ v, B v → U v = data v) ∧
    ∀ V : OmegaNode axis → QStar,
      (∀ v, B v → V v = data v) →
        omegaEnergyOn axis U F ≤ omegaEnergyOn axis V F

/-- Re-enumerating a finite duplicate-free primitive edge support does not
change the Dirichlet minimizers, provided boundary and data stay fixed. -/
theorem omegaFiniteDirichletLeast_perm (axis : TreeN)
    (F G : List (OmegaOrientedEdge axis))
    (hF : NodupL F) (hG : NodupL G)
    (same : ∀ e, InL e F ↔ InL e G)
    (B : OmegaNode axis → Prop)
    (data U : OmegaNode axis → QStar) :
    omegaFiniteDirichletLeast axis F B data U ↔
      omegaFiniteDirichletLeast axis G B data U := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro V hV
    calc
      omegaEnergyOn axis U G = omegaEnergyOn axis U F :=
        (omegaEnergyOn_perm axis U F G hF hG same).symm
      _ ≤ omegaEnergyOn axis V F := h.2 V hV
      _ = omegaEnergyOn axis V G :=
        omegaEnergyOn_perm axis V F G hF hG same
  · intro h
    refine ⟨h.1, ?_⟩
    intro V hV
    calc
      omegaEnergyOn axis U F = omegaEnergyOn axis U G :=
        omegaEnergyOn_perm axis U F G hF hG same
      _ ≤ omegaEnergyOn axis V G := h.2 V hV
      _ = omegaEnergyOn axis V F :=
        (omegaEnergyOn_perm axis V F G hF hG same).symm

end Rootless
end LocalStar
