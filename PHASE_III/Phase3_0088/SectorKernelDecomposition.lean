import Phase3_0088.NamedGalerkinDensity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "O" => omegaHaarCompletion_zero p
local notation "plus" => omegaHaarCompletion_add p
local notation "anchor" => OmegaHaarAnchorIndex.mk root b
local notation "P" => omegaHaarCompletion_reminimize p anchor
local notation "R" => D (S (-𝟙) (r163EdgeUnit p (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root))) (p3bzRadialLimit p root b)
local notation "cs" => omegaSelectedChildIndices (TreeN.succ b)
local notation "k" => ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ b)))
local notation "coord" => r164EdgeCoord p

theorem p3cl_sector_closure_iff (X : H) : P3ccSectorClosure p root cs X ↔
    P3cgSupported p root b X ∧ P X = O ∧ E X R = 𝟘 := by
  constructor
  · intro hx
    refine ⟨p3cg_closed_supported p root b X hx, p3ce_sector_reminimize_zero p root b cs X
      (omegaSelectedChildIndices_nodup _) (fun _ h => h) hx,?_⟩
    obtain ⟨ms,hm,hl⟩ := hx
    rw [omegaHaarCompletion_pair_comm p X R]
    exact p3cb_radial_residual_closed p root b X ms hm hl
  · induction X using Quotient.ind with
    | _ A =>
      intro h
      exact p3cl_named_sector_in_closure p root b A h.1 h.2.1 h.2.2

def p3clRadialProjection (X : H) : H := S (TreeR.ofQ (inv k) * E X R) R

theorem p3cl_radial_projection_pair (X : H) : E (p3clRadialProjection p root b X) R = E X R := by
  have hRR : E R R = TreeR.ofQ k := by
    rw [omegaHaarCompletion_pair_self,p3ca_radial_capacity_attained]
  unfold p3clRadialProjection
  rw [omegaHaarCompletion_pair_scale_left,hRR,mul_right_comm (TreeR.ofQ (inv k)) (E X R),
    ← TreeR.ofQ_mul,LocalStar.inv_mul_self (omegaNoteArity_branching_den_ne_zero b),TreeR.ofQ_one,one_mul]

theorem p3cl_radial_projection_kernel (X : H) : P (p3clRadialProjection p root b X) = O := by
  unfold p3clRadialProjection
  rw [omegaHaarCompletion_reminimize_scale,p3cg_residual_kernel,omegaHaarCompletion_scale_zeroVector]

theorem p3cl_radial_projection_supported (X : H) : P3cgSupported p root b (p3clRadialProjection p root b X) := by
  intro e he
  unfold p3clRadialProjection r164EdgeCoord
  rw [omegaHaarCompletion_pair_scale_left]
  change _ * coord R e = 𝟘
  rw [p3cg_residual_supported p root b e he,mul_zero]

theorem p3cl_reminimize_supported (X : H) : P3cgSupported p root b (P X) := by
  intro e he
  rw [r164EdgeCoord_drop]
  exact omegaHaarCompletion_reminimize_omittedEdge_zero p anchor X e (fun n hn => he (Or.inr ⟨n,hn⟩))

def p3clSectorVariation (X : H) : H := D (D X (P X)) (p3clRadialProjection p root b X)

local notation "V" => p3clSectorVariation p root b
local notation "B" => p3clRadialProjection p root b

theorem p3cl_sector_variation_in_closure (X : H) (hs : P3cgSupported p root b X) : P3ccSectorClosure p root cs (V X) := by
  apply (p3cl_sector_closure_iff p root b (V X)).mpr
  refine ⟨?_,?_,?_⟩
  · intro e he
    unfold p3clSectorVariation r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left]
    change coord X e + -coord (P X) e + -coord (B X) e = 𝟘
    rw [hs e he,p3cl_reminimize_supported p root b X e he,p3cl_radial_projection_supported p root b X e he,neg_zero,add_zero,add_zero]
  · unfold p3clSectorVariation
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_idem,p3cl_radial_projection_kernel,
      (omegaHaarCompletion_difference_zero_iff p (P X) (P X)).mpr rfl,
      (omegaHaarCompletion_difference_zero_iff p O O).mpr rfl]
  · have hPR : E (P X) R = 𝟘 := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint,p3cg_residual_kernel,omegaHaarCompletion_pair_zero_right]
    unfold p3clSectorVariation
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,hPR,neg_zero,add_zero,p3cl_radial_projection_pair,add_neg_cancel]

theorem p3cl_sector_decomposition (X : H) : X = plus (plus (V X) (B X)) (P X) := by
  unfold p3clSectorVariation
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,LocalStar.sub_add_cancel',LocalStar.sub_add_cancel']

theorem p3cl_sector_decomposition_orthogonal (X : H) (hs : P3cgSupported p root b X) :
    E (V X) (B X) = 𝟘 ∧ E (V X) (P X) = 𝟘 ∧ E (B X) (P X) = 𝟘 := by
  have h := (p3cl_sector_closure_iff p root b (V X)).mp (p3cl_sector_variation_in_closure p root b X hs)
  refine ⟨?_,?_,?_⟩
  · unfold p3clRadialProjection
    rw [omegaHaarCompletion_pair_scale_right,h.2.2,mul_zero]
  · rw [← omegaHaarCompletion_reminimize_selfAdjoint p anchor (V X) X,h.2.1,omegaHaarCompletion_pair_zero_left]
  · rw [← omegaHaarCompletion_reminimize_selfAdjoint p anchor (B X) X,p3cl_radial_projection_kernel,omegaHaarCompletion_pair_zero_left]

theorem p3cl_sector_kernel_decomposition (X : H) (hs : P3cgSupported p root b X) (hp : P X = O) :
    P3ccSectorClosure p root cs (V X) ∧ X = plus (V X) (B X) ∧ E (V X) (B X) = 𝟘 := by
  have h := p3cl_sector_decomposition p root b X
  rw [hp] at h
  have hz : plus (plus (V X) (B X)) O = plus (V X) (B X) := by
    apply omegaHaarCompletion_pair_ext p
    intro Y
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_zero_right,add_zero]
  exact ⟨p3cl_sector_variation_in_closure p root b X hs,h.trans hz,(p3cl_sector_decomposition_orthogonal p root b X hs).1⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cl_sector_closure_iff
#print axioms LocalStar.Rootless.p3clRadialProjection
#print axioms LocalStar.Rootless.p3cl_radial_projection_pair
#print axioms LocalStar.Rootless.p3cl_radial_projection_kernel
#print axioms LocalStar.Rootless.p3cl_radial_projection_supported
#print axioms LocalStar.Rootless.p3cl_reminimize_supported
#print axioms LocalStar.Rootless.p3clSectorVariation
#print axioms LocalStar.Rootless.p3cl_sector_variation_in_closure
#print axioms LocalStar.Rootless.p3cl_sector_decomposition
#print axioms LocalStar.Rootless.p3cl_sector_decomposition_orthogonal
#print axioms LocalStar.Rootless.p3cl_sector_kernel_decomposition
