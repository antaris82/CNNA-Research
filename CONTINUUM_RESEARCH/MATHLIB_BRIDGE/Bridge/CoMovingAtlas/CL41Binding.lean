import Bridge.CoMovingAtlas.CL41Atlas
import Bridge.RealEvaluation
-- CL-41 (claim 658321d3daf34df58ad934b994226c83): accepted candidate file candidates/CL-41/658321d3daf34df58ad934b994226c83/CL41Binding.lean, body verbatim; integrated as comparison module Bridge.CoMovingAtlas.CL41Binding.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open CSR CRing TreeR
open LocalStar LocalStar.Rootless
open NullSectorTask26 NullSectorTask27 CNNAComparison

noncomputable section

namespace CL41

def spatialWrite (w : Model) : R175Coordinates :=
  ⟨𝟘, realInput (w 0), realInput (w 1), realInput (w 2)⟩

def spatialRead (x : R175Coordinates) : Model :=
  WithLp.toLp 2 ![realValue x.y2, realValue x.y3, realValue x.y4]

theorem spatial_read_write (w : Model) : spatialRead (spatialWrite w) = w := by
  apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
  funext i
  fin_cases i <;> exact realInput_spec _

theorem actual_transition_comparison (o : N) (b : TreeN) (c : Child (r248Arity b))
    (r : R248Word b) (s t : Index) (x : Model)
    (k : ↥(concreteAtlas.cover s ∩ concreteAtlas.cover t)) :
    spatialRead (r175Coords o (frame o b c r t)
      (move o s t (r175Embed o (frame o b c r s) (spatialWrite x)))) =
      ((concreteAtlas.transition s t k : ↥GvisModel) : Model ≃ₗᵢ[ℝ] Model) x := by
  rw [chart_readback,spatial_read_write]
  have he : concreteAtlas.transition s t k = 1 :=
    orbit_transition overlapCover overlap_open overlap_covers s t k
  rw [he]
  rfl

theorem consecutive_overlap (s : Index) :
    s + TreeZ.oneZ ∈ overlapCover s ∩ overlapCover (s + TreeZ.oneZ) :=
  ⟨Or.inr rfl,Or.inl rfl⟩

end CL41
