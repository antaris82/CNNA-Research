import Phase3_0090.ErrorDecomposition

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "plus" => omegaHaarCompletion_add p
local notation "M" => p3cmEdgeMask p (p3cmSectorFlag root b)
local notation "P" => omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root b)
local notation "B" => p3clRadialProjection p root b
local notation "W" => p3cmAmbientVariation p root b

theorem p3co_reminimize_mask (X : H) : P (M X) = P X := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  calc
    E Y (P (M X)) = E (P Y) (M X) := (omegaHaarCompletion_reminimize_selfAdjoint p (OmegaHaarAnchorIndex.mk root b) Y (M X)).symm
    _ = E (M (P Y)) X := (p3cm_edge_mask_selfAdjoint p (p3cmSectorFlag root b) (P Y) X).symm
    _ = E (P Y) X := by rw [p3cm_sector_mask_fixed p root b (P Y) (p3cl_reminimize_supported p root b Y)]
    _ = E Y (P X) := omegaHaarCompletion_reminimize_selfAdjoint p (OmegaHaarAnchorIndex.mk root b) Y X

theorem p3co_radial_mask (X : H) : B (M X) = B X := by
  have hR := p3cm_sector_mask_fixed p root b
    (D (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root))) (p3bzRadialLimit p root b))
    (fun e he => p3cg_residual_supported p root b e he)
  unfold p3clRadialProjection
  rw [p3cm_edge_mask_selfAdjoint p (p3cmSectorFlag root b) X _,hR]


theorem p3co_ambient_decomposition (X : H) :
    X = plus (D X (M X)) (plus (plus (W X) (B X)) (P X)) := by
  have h := p3cn_ambient_decomposition p root b X
  rw [p3co_radial_mask p root b X,p3co_reminimize_mask p root b X] at h
  exact h

theorem p3co_ambient_pairwise_orthogonal (X : H) :
    E (D X (M X)) (W X) = 𝟘 ∧ E (D X (M X)) (B X) = 𝟘 ∧
    E (D X (M X)) (P X) = 𝟘 ∧ E (W X) (B X) = 𝟘 ∧
    E (W X) (P X) = 𝟘 ∧ E (B X) (P X) = 𝟘 := by
  have h := p3cn_ambient_pairwise_orthogonal p root b X
  rw [p3co_radial_mask p root b X,p3co_reminimize_mask p root b X] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3co_reminimize_mask
#print axioms LocalStar.Rootless.p3co_radial_mask
#print axioms LocalStar.Rootless.p3co_ambient_decomposition
#print axioms LocalStar.Rootless.p3co_ambient_pairwise_orthogonal
