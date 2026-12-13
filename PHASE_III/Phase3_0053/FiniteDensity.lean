import Phase3_0052.CarrierTransport
import Rootless_Global.G545HaarNamedLimitTruncation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero)
local notation "H" => R174Vector o
local notation "P" => r164EdgeProjection o
local notation "D" => omegaHaarCompletion_difference o

theorem p3bc_edge_projection_support (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (X : H) :
    r178FiniteSupported o F (P F X) := by
  intro e he
  exact r164EdgeSum_coord_out o F hF _ e he

theorem p3bc_edge_residual_cost (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (X : H)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (omegaHaarNamedEnergyCompletion_pinned o (D X (P F X))).potential e =
      omegaRealPrimitiveExteriorCost (omegaHaarNamedEnergyCompletion_pinned o X).potential F e := by
  unfold omegaRealEdgeCost omegaRealPrimitiveExteriorCost
  rw [omegaHaarCompletion_difference_pinned,omegaRealEdgeDrop_sub,← r164EdgeCoord_drop o (P F X) e]
  unfold r164EdgeProjection
  cases he : memB e F with
  | true =>
    rw [r164EdgeSum_coord_in o F hF _ e ((memB_iff e F).mp he),r164EdgeCoord_drop,add_neg_cancel,zero_mul] <;> rfl
  | false =>
    rw [r164EdgeSum_coord_out o F hF _ e ((memB_false_iff e F).mp he),neg_zero,add_zero] <;> rfl

theorem p3bc_edge_projection_error (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (X : H) (r : QStar)
    (ht : OmegaRealPrimitiveExteriorBound (omegaHaarNamedEnergyCompletion_pinned o X).potential F r) :
    r73HaarSqDist o X (P F X) ≤ TreeR.ofQ r := by
  unfold r73HaarSqDist
  apply (omegaHaarCompletion_energy_exact o (D X (P F X))).2
  intro a ha
  obtain ⟨G,hG,rfl⟩ := ha
  unfold omegaRealEnergyOn
  rw [SComplex.sumRL_congr G (fun e _ => p3bc_edge_residual_cost o F hF X e)]
  exact ht G hG

theorem p3bc_finite_density (X : H) (k : TreeN) :
    ∃ F : List (OmegaOrientedEdge TreeN.zero), NodupL F ∧ r178FiniteSupported o F (P F X) ∧
      r73HaarSqDist o X (P F X) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨F,hF,ht⟩ := omegaHaarCompletion_tailTight o X k
  exact ⟨F,hF,p3bc_edge_projection_support o F hF X,p3bc_edge_projection_error o F hF X _ ht⟩

theorem p3bc_named_density (X : OmegaHaarNamedEnergyCauchy o) (k : TreeN) :
    r73HaarSqDist o (omegaHaarNamedEnergy_class o X)
      (P ((omegaHaarNamedEnergyLimit_truncation o X).cuts k) (omegaHaarNamedEnergy_class o X)) ≤
        TreeR.ofQ (eps (K := QStar) (TreeN.succ (k+k))) := by
  exact p3bc_edge_projection_error o _ ((omegaHaarNamedEnergyLimit_truncation o X).nodup k) _ _
    ((omegaHaarNamedEnergyLimit_truncation o X).tail k)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bc_edge_projection_support
#print axioms LocalStar.Rootless.p3bc_edge_residual_cost
#print axioms LocalStar.Rootless.p3bc_edge_projection_error
#print axioms LocalStar.Rootless.p3bc_finite_density
#print axioms LocalStar.Rootless.p3bc_named_density
