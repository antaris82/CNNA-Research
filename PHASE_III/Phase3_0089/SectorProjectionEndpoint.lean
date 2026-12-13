import Phase3_0088.SectorKernelDecomposition
import Phase3_0072.NestedGalerkin

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy Ground FTree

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
local notation "V" => p3clSectorVariation p root b
local notation "B" => p3clRadialProjection p root b
local notation "Q" => p3cjRealProject p root (TreeN.succ b)
local notation "normal" => p3ciSectorNormal p root (TreeN.succ b)
local notation "ball" => (fun n => FTree.verts (Tfull (TreeN.succ (TreeN.succ b)) n))

private theorem zeroDiff (X : H) : D X O = X := by
  apply omegaHaarCompletion_pair_ext p
  intro Y
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem p3cm_variation_kernel (X : H) : P (V X) = O ∧ E (V X) R = 𝟘 := by
  refine ⟨?_,?_⟩
  · unfold p3clSectorVariation
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_idem,p3cl_radial_projection_kernel,
      (omegaHaarCompletion_difference_zero_iff p (P X) (P X)).mpr rfl,
      (omegaHaarCompletion_difference_zero_iff p O O).mpr rfl]
  · have hPR : E (P X) R = 𝟘 := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint,p3cg_residual_kernel,omegaHaarCompletion_pair_zero_right]
    unfold p3clSectorVariation
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,hPR,neg_zero,add_zero,p3cl_radial_projection_pair,add_neg_cancel]

theorem p3cm_radial_selfAdjoint : R165SelfAdjoint p B := by
  intro X Y
  unfold p3clRadialProjection
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm p R Y,mul_assoc,mul_assoc,
    mul_comm (E X R) (E Y R)]

theorem p3cm_variation_selfAdjoint : R165SelfAdjoint p V := by
  intro X Y
  unfold p3clSectorVariation
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_reminimize_selfAdjoint,p3cm_radial_selfAdjoint p root b X Y]

theorem p3cm_variation_fixed (X : H) (hP : P X = O) (hR : E X R = 𝟘) : V X = X := by
  unfold p3clSectorVariation p3clRadialProjection
  rw [hP,hR,mul_zero,omegaHaarCompletion_scale_zero,zeroDiff,zeroDiff]

theorem p3cm_variation_idem (X : H) : V (V X) = V X :=
  p3cm_variation_fixed p root b (V X) (p3cm_variation_kernel p root b X).1 (p3cm_variation_kernel p root b X).2

theorem p3cm_variation_contraction (X : H) : omegaHaarCompletion_energy p (V X) ≤ omegaHaarCompletion_energy p X :=
  p3b_projection_contraction p V (p3cm_variation_selfAdjoint p root b) (p3cm_variation_idem p root b) X

theorem p3cm_normal_kernel (w : Word (Child (TreeN.succ (TreeN.succ b)))) : P (normal w) = O := by
  let m : OmegaCoMovingMove := ⟨omegaSelectedWordNode TreeN.zero root w,cs,omegaSelectedChildIndices_nodup _,𝟙⟩
  have hm : p3cbMovesVector p [m] = normal w := by
    change plus (S (TreeR.ofQ (𝟙 : QStar)) (normal w)) O = normal w
    rw [TreeR.ofQ_one,omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]
  rw [← hm]
  apply p3ce_moves_reminimize_zero p root b cs [m] (omegaSelectedChildIndices_nodup _) (fun _ h => h)
  intro t ht
  change t = m ∨ False at ht
  cases ht with
  | inl he => subst t; exact ⟨omegaRegularSectorNode_selected root (TreeN.succ b) w,rfl⟩
  | inr hf => exact hf.elim

theorem p3cm_normal_variation_source (X : H) (w : Word (Child (TreeN.succ (TreeN.succ b)))) : E (normal w) (V X) = E (normal w) X := by
  have hP : E (normal w) (P X) = 𝟘 := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint p anchor (normal w) X,p3cm_normal_kernel,omegaHaarCompletion_pair_zero_left]
  have hR : E (normal w) R = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm p (normal w) R]
    exact p3cb_radial_residual_word_normal p root b w
  unfold p3clSectorVariation p3clRadialProjection
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,hP,
    omegaHaarCompletion_pair_scale_right,hR,mul_zero,neg_zero,add_zero,add_zero]

theorem p3cm_galerkin_variation (n : TreeN) (X : H) : Q n (V X) = Q n X := by
  apply p3bu_normal_solution_unique p (ball n) normal _ _ X
  · intro w hw
    exact (p3cj_real_normal_equation p root (TreeN.succ b) n (V X) w hw).trans (p3cm_normal_variation_source p root b X w)
  · exact p3cj_real_normal_equation p root (TreeN.succ b) n X

theorem p3cm_galerkin_limit (X : H) (hs : P3cgSupported p root b X) :
    OmegaHaarCompletionConverges p (fun n => Q n X) (V X) := by
  rw [show (fun n => Q n X) = (fun n => Q n (V X)) from funext (fun n => (p3cm_galerkin_variation p root b n X).symm)]
  exact p3cj_real_project_converges_on_closure p root (TreeN.succ b) (V X) (p3cl_sector_variation_in_closure p root b X hs)

theorem p3cm_galerkin_limit_bound (n : TreeN) (X : H) :
    r73HaarSqDist p (V X) (Q n X) ≤
      (𝟙 + TreeR.ofQ (inv k + -𝟙)) * r73HaarSqDist p (V X) (r164EdgeProjection p (p3cgSectorCut root b (TreeN.succ n)) (V X)) := by
  rw [← p3cm_galerkin_variation p root b n X]
  exact p3cl_galerkin_cut_estimate p root b n (V X) (p3cm_variation_kernel p root b X).1 (p3cm_variation_kernel p root b X).2

theorem p3cm_galerkin_nested_energy (n m : TreeN) (hn : TreeN.PathLE n m) (X : H) :
    E (Q m X) (Q m X) = E (Q n X) (Q n X) + E (D (Q m X) (Q n X)) (D (Q m X) (Q n X)) :=
  p3bv_nested_normal_pythagoras p (ball n) (ball m) normal
    (p3cjRealCoefficient p root (TreeN.succ b) n X) (p3cjRealCoefficient p root (TreeN.succ b) m X) X
    (fun _ h => Tfull_nested hn h) (p3cj_real_normal_equation p root (TreeN.succ b) n X)
    (p3cj_real_normal_equation p root (TreeN.succ b) m X)

theorem p3cm_radial_scalar_pair (t : TreeR QStar) : TreeR.ofQ (inv k) * E (S t R) R = t := by
  have hRR : E R R = TreeR.ofQ k := by rw [omegaHaarCompletion_pair_self,p3ca_radial_capacity_attained]
  rw [omegaHaarCompletion_pair_scale_left,hRR,mul_left_comm (TreeR.ofQ (inv k)) t,
    ← TreeR.ofQ_mul,LocalStar.inv_mul_self (omegaNoteArity_branching_den_ne_zero b),TreeR.ofQ_one,mul_one]

theorem p3cm_radial_scalar_injective (t u : TreeR QStar) (h : S t R = S u R) : t = u := by
  have he := congrArg (fun Z => TreeR.ofQ (inv k) * E Z R) h
  rw [p3cm_radial_scalar_pair,p3cm_radial_scalar_pair] at he
  exact he

theorem p3cm_sector_decomposition_unique (X Y Z : H) (t : TreeR QStar)
    (hY : P3ccSectorClosure p root cs Y) (hZ : P Z = Z) (hX : X = plus (plus Y (S t R)) Z) :
    V X = Y ∧ B X = S t R ∧ P X = Z := by
  have hy := (p3cl_sector_closure_iff p root b Y).mp hY
  have hp : P X = Z := by
    rw [hX,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,hy.2.1,
      omegaHaarCompletion_reminimize_scale,p3cg_residual_kernel,omegaHaarCompletion_scale_zeroVector,hZ,
      omegaHaarCompletion_zero_add,omegaHaarCompletion_zero_add]
  have hz : E Z R = 𝟘 := by
    calc
      E Z R = E (P Z) R := congrArg (fun W => E W R) hZ.symm
      _ = E Z (P R) := omegaHaarCompletion_reminimize_selfAdjoint p anchor Z R
      _ = 𝟘 := by rw [p3cg_residual_kernel,omegaHaarCompletion_pair_zero_right]
  have he : E X R = E (S t R) R := by
    rw [hX,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_left,hy.2.2,hz,zero_add,add_zero]
  have hb : B X = S t R := by
    unfold p3clRadialProjection
    rw [he,p3cm_radial_scalar_pair]
  refine ⟨?_,hb,hp⟩
  unfold p3clSectorVariation
  rw [hp,hb]
  apply omegaHaarCompletion_pair_ext p
  intro W
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,hX,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    add_assoc (E W Y + E W (S t R)) (E W Z) (-E W Z),add_neg_cancel,add_zero,
    add_assoc,add_neg_cancel,add_zero]

theorem p3cm_kernel_scalar_split (X : H) (hs : P3cgSupported p root b X) (hp : P X = O) :
    ∃ t : TreeR QStar, P3ccSectorClosure p root cs (V X) ∧ X = plus (V X) (S t R) ∧
      ∀ (Y : H) (u : TreeR QStar), P3ccSectorClosure p root cs Y → X = plus Y (S u R) → Y = V X ∧ u = t := by
  let t := TreeR.ofQ (inv k) * E X R
  have h := p3cl_sector_kernel_decomposition p root b X hs hp
  refine ⟨t,h.1,h.2.1,?_⟩
  intro Y u hy hx
  have h0 : P O = O := omegaHaarCompletion_reminimize_zero p anchor
  have hx' : X = plus (plus Y (S u R)) O := by rw [omegaHaarCompletion_add_zero]; exact hx
  have hu := p3cm_sector_decomposition_unique p root b X Y O u hy h0 hx'
  exact ⟨hu.1.symm,p3cm_radial_scalar_injective p root b u t hu.2.1.symm⟩

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cm_variation_kernel
#print axioms LocalStar.Rootless.p3cm_radial_selfAdjoint
#print axioms LocalStar.Rootless.p3cm_variation_selfAdjoint
#print axioms LocalStar.Rootless.p3cm_variation_fixed
#print axioms LocalStar.Rootless.p3cm_variation_idem
#print axioms LocalStar.Rootless.p3cm_variation_contraction
#print axioms LocalStar.Rootless.p3cm_normal_kernel
#print axioms LocalStar.Rootless.p3cm_normal_variation_source
#print axioms LocalStar.Rootless.p3cm_galerkin_variation
#print axioms LocalStar.Rootless.p3cm_galerkin_limit
#print axioms LocalStar.Rootless.p3cm_galerkin_limit_bound
#print axioms LocalStar.Rootless.p3cm_galerkin_nested_energy
#print axioms LocalStar.Rootless.p3cm_radial_scalar_pair
#print axioms LocalStar.Rootless.p3cm_radial_scalar_injective
#print axioms LocalStar.Rootless.p3cm_sector_decomposition_unique
#print axioms LocalStar.Rootless.p3cm_kernel_scalar_split
