import Phase3_0089.AmbientSectorProjection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "en" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "plus" => omegaHaarCompletion_add p
local notation "M" => p3cmEdgeMask p (p3cmSectorFlag root b)
local notation "P" => omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root b)
local notation "B" => p3clRadialProjection p root b
local notation "W" => p3cmAmbientVariation p root b
local notation "Q" => p3cjRealProject p root (TreeN.succ b)

theorem p3cn_galerkin_absorbs_ambient (n : TreeN) (X : H) : Q n (W X) = Q n X :=
  (p3cm_galerkin_variation p root b n (M X)).trans (p3cm_galerkin_mask p root b n X)

theorem p3cn_ambient_absorbs_galerkin (n : TreeN) (X : H) : W (Q n X) = Q n X := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  calc
    E Y (W (Q n X)) = E (W Y) (Q n X) := (p3cm_ambient_variation_selfAdjoint p root b Y (Q n X)).symm
    _ = E (Q n (W Y)) X := (p3cj_real_project_selfAdjoint p root (TreeN.succ b) n (W Y) X).symm
    _ = E (Q n Y) X := congrArg (fun Z => E Z X) (p3cn_galerkin_absorbs_ambient p root b n Y)
    _ = E Y (Q n X) := p3cj_real_project_selfAdjoint p root (TreeN.succ b) n Y X

theorem p3cn_total_error_split (n : TreeN) (X : H) :
    en (D X (Q n X)) = en (D (W X) (Q n X)) + en (D X (W X)) := by
  have h := p3b_projection_error_split p W (p3cm_ambient_variation_selfAdjoint p root b)
    (p3cm_ambient_variation_idem p root b) (Q n X) X
  rw [p3cn_ambient_absorbs_galerkin p root b n X,
    r165SelfAdjoint_difference p W (p3cm_ambient_variation_selfAdjoint p root b) X (Q n X),
    p3cn_ambient_absorbs_galerkin p root b n X] at h
  exact h

theorem p3cn_ambient_decomposition (X : H) :
    X = plus (D X (M X)) (plus (plus (W X) (B (M X))) (P (M X))) := by
  have h := p3cl_sector_decomposition p root b (M X)
  change M X = plus (plus (W X) (B (M X))) (P (M X)) at h
  rw [← h]
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,LocalStar.sub_add_cancel']

theorem p3cn_mask_residual_orthogonal (X Y : H) (hy : P3cgSupported p root b Y) :
    E (D X (M X)) Y = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_left,p3cm_edge_mask_selfAdjoint p (p3cmSectorFlag root b) X Y,
    p3cm_sector_mask_fixed p root b Y hy,add_neg_cancel]

theorem p3cn_ambient_pairwise_orthogonal (X : H) :
    E (D X (M X)) (W X) = 𝟘 ∧ E (D X (M X)) (B (M X)) = 𝟘 ∧
    E (D X (M X)) (P (M X)) = 𝟘 ∧ E (W X) (B (M X)) = 𝟘 ∧
    E (W X) (P (M X)) = 𝟘 ∧ E (B (M X)) (P (M X)) = 𝟘 := by
  have hv := p3cg_closed_supported p root b (W X) (p3cm_ambient_variation_closed p root b X)
  have hb := p3cl_radial_projection_supported p root b (M X)
  have hp := p3cl_reminimize_supported p root b (M X)
  have h := p3cl_sector_decomposition_orthogonal p root b (M X) (p3cm_sector_mask_supported p root b X)
  exact ⟨p3cn_mask_residual_orthogonal p root b X (W X) hv,
    p3cn_mask_residual_orthogonal p root b X (B (M X)) hb,
    p3cn_mask_residual_orthogonal p root b X (P (M X)) hp,h.1,h.2.1,h.2.2⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cn_galerkin_absorbs_ambient
#print axioms LocalStar.Rootless.p3cn_ambient_absorbs_galerkin
#print axioms LocalStar.Rootless.p3cn_total_error_split
#print axioms LocalStar.Rootless.p3cn_ambient_decomposition
#print axioms LocalStar.Rootless.p3cn_mask_residual_orthogonal
#print axioms LocalStar.Rootless.p3cn_ambient_pairwise_orthogonal
