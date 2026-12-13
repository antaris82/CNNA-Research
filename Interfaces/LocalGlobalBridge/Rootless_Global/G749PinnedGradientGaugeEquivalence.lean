import Rootless_Global.G748LocatedEnergyRange

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def r29SquareGradient := {g : OmegaOrientedEdge TreeN.zero → TreeR QStar // r28SquareBound g}

def r29GradientOf (a : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier a) : r29SquareGradient :=
  ⟨omegaRealEdgeDrop U.potential, r28Gradient_squareBound a U⟩

def r29IntegralOf (a : OmegaNode TreeN.zero)
    (g : r29SquareGradient) : OmegaPinnedRealEnergyCarrier a :=
  r28PinnedIntegral a g.1 g.2

theorem r29IntegralOf_gradient (a : OmegaNode TreeN.zero)
    (U : OmegaPinnedRealEnergyCarrier a) :
    r29IntegralOf a (r29GradientOf a U) = U :=
  r28PinnedIntegral_inverse a U

theorem r29GradientOf_integral (a : OmegaNode TreeN.zero)
    (g : r29SquareGradient) :
    r29GradientOf a (r29IntegralOf a g) = g := by
  apply Subtype.ext
  funext e
  exact r28PinnedIntegral_edge a g.1 g.2 e

theorem r29GradientOf_bijective (a : OmegaNode TreeN.zero) :
    Function.Injective (r29GradientOf a) ∧
    Function.Surjective (r29GradientOf a) := by
  constructor
  · intro U V h
    have hh := congrArg (r29IntegralOf a) h
    rw [r29IntegralOf_gradient, r29IntegralOf_gradient] at hh
    exact hh
  · intro g
    exact ⟨r29IntegralOf a g, r29GradientOf_integral a g⟩

theorem r29GradientOf_rebase {a : OmegaNode TreeN.zero}
    (U : OmegaPinnedRealEnergyCarrier a) (b : OmegaNode TreeN.zero) :
    r29GradientOf b (omegaPinnedRealRebase U b) = r29GradientOf a U := by
  apply Subtype.ext
  funext e
  exact omegaPinnedRealRebase_edgeDrop U b e

theorem r29IntegralOf_rebase (a b : OmegaNode TreeN.zero)
    (g : r29SquareGradient) :
    omegaPinnedRealRebase (r29IntegralOf a g) b = r29IntegralOf b g := by
  apply omegaPinnedReal_eq_of_edgeDrops
  intro e
  rw [omegaPinnedRealRebase_edgeDrop]
  change omegaRealEdgeDrop (r28PinnedIntegral a g.1 g.2).potential e =
    omegaRealEdgeDrop (r28PinnedIntegral b g.1 g.2).potential e
  rw [r28PinnedIntegral_edge, r28PinnedIntegral_edge]

theorem r29IntegralOf_energyOn (a : OmegaNode TreeN.zero)
    (g : r29SquareGradient) (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaRealEnergyOn (r29IntegralOf a g).potential F =
      SComplex.sumRL F (fun e => g.1 e * g.1 e) :=
  r28GradientIntegral_energyOn a g.1 F

theorem r29HaarRepresentable_gradient (a : OmegaNode TreeN.zero)
    (g : r29SquareGradient) :
    r26HaarRepresentable a (r29IntegralOf a g) ↔
      r26EdgeNaming g.1 ∧
      Nonempty (TreeR.SupData (OmegaRealEdgeSquareSampleSet g.1)) := by
  have h := r26HaarRepresentable_iff_names_sup a (r29IntegralOf a g)
  have he : omegaRealEdgeDrop (r29IntegralOf a g).potential = g.1 := by
    funext e
    exact r28PinnedIntegral_edge a g.1 g.2 e
  have hs : OmegaRealSampleEnergySet (r29IntegralOf a g).potential =
      OmegaRealEdgeSquareSampleSet g.1 :=
    r28GradientIntegral_sampleSet a g.1
  rw [he, hs] at h
  exact h

theorem r29HaarRepresentable_rebase {a : OmegaNode TreeN.zero}
    (U : OmegaPinnedRealEnergyCarrier a) (b : OmegaNode TreeN.zero) :
    r26HaarRepresentable a U ↔
      r26HaarRepresentable b (omegaPinnedRealRebase U b) := by
  let g := r29GradientOf a U
  have hU : r29IntegralOf a g = U := r29IntegralOf_gradient a U
  have hV : r29IntegralOf b g = omegaPinnedRealRebase U b := by
    rw [← hU]
    exact (r29IntegralOf_rebase a b g).symm
  calc
    r26HaarRepresentable a U ↔
      r26HaarRepresentable a (r29IntegralOf a g) := by rw [hU]
    _ ↔ r26HaarRepresentable b (r29IntegralOf b g) :=
      (r29HaarRepresentable_gradient a g).trans
        (r29HaarRepresentable_gradient b g).symm
    _ ↔ r26HaarRepresentable b (omegaPinnedRealRebase U b) := by rw [hV]

end Rootless
end LocalStar
