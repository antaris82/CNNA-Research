import Phase3_0087.GalerkinCutFlow
import ConsolidatedR61.HaarCauchySchwarz
import LocalStar.Embedding

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

section
variable (b : TreeN)
local notation "k" => ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ b)))

theorem p3cl_tail_factor : inv k + -𝟙 = inv (natCast (K := QStar) (TreeN.succ b)) := by
  let d : QStar := natCast (TreeN.succ b)
  let a := omegaNoteArity (TreeN.succ b)
  have ha : a = 𝟙 + d := rfl
  have hd : d ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) b
  have hka : k * a = d := by
    change (𝟙 + -inv a) * a = d
    rw [right_distrib,one_mul,neg_mul,LocalStar.inv_mul_self (omegaNoteArity_ne_zero (TreeN.succ b)),ha]
    rw [add_comm (𝟙 : QStar) d,add_assoc,add_neg_cancel,add_zero]
  have hi : inv k = a * inv d := by
    apply TField.mul_left_cancel' (omegaNoteArity_branching_den_ne_zero b)
    rw [LocalStar.mul_inv_self (omegaNoteArity_branching_den_ne_zero b),← mul_assoc,hka,LocalStar.mul_inv_self hd]
  rw [hi,ha,right_distrib,one_mul,LocalStar.mul_inv_self hd,add_assoc,add_neg_cancel,add_zero]

theorem p3cl_tail_factor_nonneg : 𝟘 ≤ TreeR.ofQ (inv k + -𝟙) := by
  rw [p3cl_tail_factor,← TreeR.ofQ_zero]
  exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ b))))

theorem p3cl_tail_factor_le_one : TreeR.ofQ (inv k + -𝟙) ≤ 𝟙 := by
  rw [p3cl_tail_factor,← TreeR.ofQ_one]
  apply TreeR.ofQ_le_ofQ
  have h := TOField.inv_le_inv (K := QStar) TOField.zero_lt_one (show (𝟙 : QStar) ≤ natCast (TreeN.succ b) from by
    rw [← TOField.natCast_one]; exact TOField.natCast_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ b)))
  rw [TOField.inv_one] at h
  exact h

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "coord" => r164EdgeCoord p
local notation "q" => (TreeN.succ (TreeN.succ b))
local notation "node" => omegaSelectedWordNode TreeN.zero root
local notation "incoming" => (fun w : Word (Child q) => (omegaParent TreeN.zero (node w),omegaIncoming TreeN.zero (node w)))
local notation "c" => TreeR.ofQ (inv ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ b))) + -𝟙)
local notation "cut" => p3cgSectorCut root b
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)

theorem p3cl_frontier_energy_le (n : TreeN) (U : H) :
    SComplex.sumRL (Ground.levelL q n) (fun w => coord U (incoming w) * coord U (incoming w)) ≤ E U U := by
  let F := mapL incoming (Ground.levelL q n)
  have hF : NodupL F := LocalStar.nodup_mapL_inj incoming (fun u v he => by
    have hh := congrArg (fun f : OmegaOrientedEdge TreeN.zero => omegaStep TreeN.zero f.1 f.2) he
    change omegaStep TreeN.zero (omegaParent TreeN.zero (node u)) (omegaIncoming TreeN.zero (node u)) =
      omegaStep TreeN.zero (omegaParent TreeN.zero (node v)) (omegaIncoming TreeN.zero (node v)) at hh
    rw [omegaStep_parent,omegaStep_parent] at hh
    exact omegaSelectedWordNode_injective TreeN.zero root u v hh) _ (Ground.nodup_levelL n)
  rw [omegaHaarCompletion_pair_self]
  have he := (omegaHaarCompletion_energy_exact p U).1 _ ⟨F,hF,rfl⟩
  change omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p U).potential F ≤ omegaHaarCompletion_energy p U at he
  unfold omegaRealEnergyOn at he
  unfold F at he
  rw [SComplex.sumRL_mapL] at he
  have h : SComplex.sumRL (Ground.levelL q n) (fun w => omegaRealEdgeCost (omegaHaarNamedEnergyCompletion_pinned p U).potential (incoming w)) =
      SComplex.sumRL (Ground.levelL q n) (fun w => coord U (incoming w) * coord U (incoming w)) := by
    apply SComplex.sumRL_congr
    intro w _
    unfold omegaRealEdgeCost
    rw [← r164EdgeCoord_drop p U (incoming w)]
  rw [h] at he
  exact he

theorem p3cl_tail_sum_bound (n : TreeN) (U : H) :
    E (p3ckFrontierTailSum p root b n (fun w => coord U (incoming w)))
      (p3ckFrontierTailSum p root b n (fun w => coord U (incoming w))) ≤ c * E U U := by
  rw [p3ck_frontier_sum_energy]
  have he : SComplex.sumRL (Ground.levelL q n) (fun w => coord U (incoming w) * (coord U (incoming w) * c)) =
      c * SComplex.sumRL (Ground.levelL q n) (fun w => coord U (incoming w) * coord U (incoming w)) := by
    rw [← SComplex.sumRL_mul_left]
    apply SComplex.sumRL_congr
    intro w _
    rw [← mul_assoc,mul_comm (coord U (incoming w) * coord U (incoming w)) c]
  rw [he]
  exact TreeR.mul_le_mul_of_nonneg_left (p3cl_tail_factor_nonneg b) (p3cl_frontier_energy_le p root b n U)

variable (N : TreeN)
local notation "Q" => p3cjRealProject p root (TreeN.succ b) N
local notation "Y" => r164EdgeProjection p (cut (TreeN.succ N))
local notation "U" => p3ckGalerkinCutResidual p root b N
local notation "Z" => (fun X => D X (Y X))
local notation "T" => (fun X => p3ckFrontierTailSum p root b (TreeN.succ N) (fun w => coord (U X) (incoming w)))
local notation "P" => omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root b)
local notation "R" => D (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p e0)) (p3bzRadialLimit p root b)

private theorem cutResidualZero (X : H) (f : OmegaOrientedEdge TreeN.zero) (hf : InL f (cut (TreeN.succ N))) : coord (Z X) f = 𝟘 := by
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left]
  change coord X f + -coord (Y X) f = 𝟘
  unfold r164EdgeProjection
  rw [r164EdgeSum_coord_in p _ (p3cg_sector_cut_nodup root b _) _ f hf,add_neg_cancel]

private theorem cutOrthogonal (X V : H) (hV : ∀ f, ¬ InL f (cut (TreeN.succ N)) → coord V f = 𝟘) : E (Z X) V = 𝟘 := by
  apply p3ck_disjoint_coordinate_pair p _ _ e0
  intro f
  cases hf : memB f (cut (TreeN.succ N)) with
  | true => exact Or.inl (cutResidualZero p root b N X f ((memB_iff f _).mp hf))
  | false => exact Or.inr (hV f ((memB_false_iff f _).mp hf))

theorem p3cl_cut_error_residual_orthogonal (X : H) : E (Z X) (U X) = 𝟘 :=
  cutOrthogonal p root b N X (U X) (p3ck_galerkin_cut_residual_supported p root b N X)

theorem p3cl_cut_galerkin_residual_identity (X : H) (hP : P X = omegaHaarCompletion_zero p) (hR : E X R = 𝟘) :
    E (U X) (U X) = -E (Z X) (T X) := by
  have hZU := p3cl_cut_error_residual_orthogonal p root b N X
  change E (D X (Y X)) (U X) = 𝟘 at hZU
  rw [omegaHaarCompletion_pair_difference_left] at hZU
  have hXU := CRing.eq_of_add_neg_eq_zero hZU
  have hUV : E (U X) (Q (Y X)) = 𝟘 := p3cj_real_project_residual p root (TreeN.succ b) N (Y X) (p3cjRealCoefficient p root (TreeN.succ b) N (Y X))
  have hVU := (omegaHaarCompletion_pair_comm p (Q (Y X)) (U X)).trans hUV
  have hUU : E (U X) (U X) = E (Y X) (U X) := by
    change E (D (Y X) (Q (Y X))) (U X) = _
    rw [omegaHaarCompletion_pair_difference_left,hVU,neg_zero,add_zero]
  have hYT : E (Y X) (T X) = 𝟘 := by
    apply p3ck_disjoint_coordinate_pair p _ _ e0
    intro f
    cases hf : memB f (cut (TreeN.succ N)) with
    | true => exact Or.inr (p3ck_frontier_sum_cut_zero p root b _ _ f ((memB_iff f _).mp hf))
    | false => exact Or.inl (r164EdgeSum_coord_out p _ (p3cg_sector_cut_nodup root b _) _ f ((memB_false_iff f _).mp hf))
  have hZT : E (Z X) (T X) = E X (T X) := by
    change E (D X (Y X)) (T X) = E X (T X)
    rw [omegaHaarCompletion_pair_difference_left,hYT,neg_zero,add_zero]
  have h := p3ck_galerkin_cut_flow_orthogonal p root b N X hP hR
  change E X (omegaHaarCompletion_add p (U X) (T X)) = 𝟘 at h
  rw [omegaHaarCompletion_pair_add_right,hXU,← hUU,← hZT] at h
  apply CRing.eq_of_add_neg_eq_zero
  rw [neg_neg]
  exact h

theorem p3cl_cut_galerkin_residual_bound (X : H) (hP : P X = omegaHaarCompletion_zero p) (hR : E X R = 𝟘) :
    E (U X) (U X) ≤ c * E (Z X) (Z X) := by
  have hcs := r61C_haarPair_cauchySchwarz p (Z X) (T X)
  have hid := p3cl_cut_galerkin_residual_identity p root b N X hP hR
  have hsq : E (U X) (U X) * E (U X) (U X) ≤ E (Z X) (Z X) * E (T X) (T X) := by
    rw [hid,neg_mul_neg]
    exact hcs
  have ht := p3cl_tail_sum_bound p root b (TreeN.succ N) (U X)
  have h := TreeR.le_trans hsq (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_pair_nonneg p (Z X)) ht)
  rw [mul_left_comm (E (Z X) (Z X)) c,← mul_assoc,mul_comm (c * E (Z X) (Z X)) (E (U X) (U X))] at h
  apply TreeR.le_of_not_lt
  intro hlt
  have hp : 𝟘 < E (U X) (U X) := TreeR.lt_of_le_of_lt
    (by have hh := TreeR.mul_le_mul_of_nonneg_left (p3cl_tail_factor_nonneg b) (omegaHaarCompletion_pair_nonneg p (Z X)); rw [mul_zero] at hh; exact hh) hlt
  exact TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left hp hlt)

theorem p3cl_galerkin_cut_estimate (X : H) (hP : P X = omegaHaarCompletion_zero p) (hR : E X R = 𝟘) :
    r73HaarSqDist p X (Q X) ≤ (𝟙 + c) * r73HaarSqDist p X (Y X) := by
  unfold r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
  have hb := p3cj_real_project_best p root (TreeN.succ b) N X (p3cjRealCoefficient p root (TreeN.succ b) N (Y X))
  change E (D X (Q X)) (D X (Q X)) ≤ E (D X (Q (Y X))) (D X (Q (Y X))) at hb
  apply TreeR.le_trans hb
  rw [p3ce_best_energy p X (Y X) (Q (Y X)) (p3cl_cut_error_residual_orthogonal p root b N X)]
  rw [right_distrib,one_mul]
  exact TreeR.add_le_add_left _ (p3cl_cut_galerkin_residual_bound p root b N X hP hR)

theorem p3cl_galerkin_cut_double (X : H) (hP : P X = omegaHaarCompletion_zero p) (hR : E X R = 𝟘) :
    r73HaarSqDist p X (Q X) ≤ r73HaarSqDist p X (Y X) + r73HaarSqDist p X (Y X) := by
  apply TreeR.le_trans (p3cl_galerkin_cut_estimate p root b N X hP hR)
  rw [right_distrib,one_mul,mul_comm c]
  apply TreeR.add_le_add_left
  have h := TreeR.mul_le_mul_of_nonneg_left (r73_sqDist_nonneg p X (Y X)) (p3cl_tail_factor_le_one b)
  rw [mul_one] at h
  exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cl_tail_factor
#print axioms LocalStar.Rootless.p3cl_tail_factor_nonneg
#print axioms LocalStar.Rootless.p3cl_tail_factor_le_one
#print axioms LocalStar.Rootless.p3cl_frontier_energy_le
#print axioms LocalStar.Rootless.p3cl_tail_sum_bound
#print axioms LocalStar.Rootless.p3cl_cut_error_residual_orthogonal
#print axioms LocalStar.Rootless.p3cl_cut_galerkin_residual_identity
#print axioms LocalStar.Rootless.p3cl_cut_galerkin_residual_bound
#print axioms LocalStar.Rootless.p3cl_galerkin_cut_estimate
#print axioms LocalStar.Rootless.p3cl_galerkin_cut_double
