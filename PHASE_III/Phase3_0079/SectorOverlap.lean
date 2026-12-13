import Phase3_0078.RadialVariational
import Rootless_Global.G361SelectedSectorNesting

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p root : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "coord" => r164EdgeCoord p
local notation "e" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "C" => (omegaHaarCompletion_scale p (-𝟙) (r163EdgeUnit p e))

def P3ccSectorClosure (cs : List TreeN) (Y : H) : Prop :=
  ∃ ms : TreeN → List OmegaCoMovingMove,
    (∀ n m, InL m (ms n) → OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs) ∧
    OmegaHaarCompletionConverges p (fun n => p3cbMovesVector p (ms n)) Y

theorem p3cc_sector_side_coordinate (cs : List TreeN) (Y : H) (hY : P3ccSectorClosure p root cs Y)
    (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root cs v) (c : TreeN) (hc : ¬ InL c cs)
    (u : OmegaNode TreeN.zero) (d : TreeN)
    (hu : (u = v ∧ d = c) ∨ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) : coord Y (u,d) = 𝟘 := by
  obtain ⟨ms,hm,hl⟩ := hY
  have hz : ∀ n, E (r163EdgeUnit p (u,d)) (p3cbMovesVector p (ms n)) = 𝟘 := by
    intro n
    rw [omegaHaarCompletion_pair_comm p (r163EdgeUnit p (u,d)) (p3cbMovesVector p (ms n))]
    change coord (p3cbMovesVector p (ms n)) (u,d) = 𝟘
    rw [p3cb_moves_vector_coordinate]
    let F := omegaFiniteCoMovingPotential (ms n)
    have hs := omegaFiniteCoMoving_sideConstant root cs (ms n) (hm n)
    have hd : omegaEdgeDrop TreeN.zero F (u,d) = 𝟘 := by
      change omegaFiniteCoMovingPotential (ms n) u + -omegaFiniteCoMovingPotential (ms n) (omegaStep TreeN.zero u d) = 𝟘
      cases hu with
      | inl he =>
        obtain ⟨rfl,rfl⟩ := he
        rw [hs u hv d hc (omegaStep TreeN.zero u d) ⟨[],rfl⟩,add_neg_cancel]
      | inr he =>
        rw [hs v hv c hc u he,hs v hv c hc _ (omega_inCone_step TreeN.zero _ u d he),add_neg_cancel]
    rw [hd,TreeR.ofQ_zero]
  change E Y (r163EdgeUnit p (u,d)) = 𝟘
  rw [omegaHaarCompletion_pair_comm p Y (r163EdgeUnit p (u,d))]
  exact p3f_pair_zero_of_strong_limit p _ Y _ hl hz

variable (b : TreeN)
local notation "j" => (TreeN.succ b)
local notation "A" => (omegaSelectedChildIndices j)
local notation "B" => (omegaSelectedChildIndices (TreeN.succ j))
local notation "L" => (p3bzRadialLimit p root b)
local notation "M" => (p3bzRadialLimit p root (TreeN.succ b))
local notation "R" => (D C L)
local notation "r" => (inv (omegaNoteArity j))
local notation "s" => (inv (omegaNoteArity (TreeN.succ j)))

theorem p3cc_radial_in_sector : P3ccSectorClosure p root A L := by
  refine ⟨fun n => omegaRadialMoves root j n (omegaGeometricVariationProfile j),?_,?_⟩
  · intro n
    exact omegaSelectedPointMoves_valid root _ _ _ _ (omegaRadialCenters_selected root j n)
  · have h : (fun n => p3cbMovesVector p (omegaRadialMoves root j n (omegaGeometricVariationProfile j))) =
        p3bxRadialVector p root j := funext (fun n => (p3cb_radial_stage_moves p root b n).symm)
    rw [h]
    exact p3bz_radial_limit_converges p root b

private theorem cutCoordZero (u : OmegaNode TreeN.zero) (d : TreeN) (hu : OmegaInCone TreeN.zero root u) :
    coord C (u,d) = 𝟘 := by
  have hn : (u,d) ≠ e := by
    intro h
    have he : u = omegaParent TreeN.zero root := congrArg Prod.fst h
    rw [he] at hu
    have ho := omega_not_inCone_child_parent TreeN.zero (omegaParent TreeN.zero root) (omegaIncoming TreeN.zero root)
    rw [omegaStep_parent] at ho
    exact ho hu
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_scale_left,r163EdgeUnit_pair_distinct p e _ hn,mul_zero]

private theorem residualSide (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root A v)
    (c : TreeN) (hc : ¬ InL c A) (u : OmegaNode TreeN.zero) (d : TreeN)
    (hu : (u = v ∧ d = c) ∨ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) : coord R (u,d) = 𝟘 := by
  have hvcone := omegaSelectedDescendant_inCone root A v hv
  have hucone : OmegaInCone TreeN.zero root u := by
    cases hu with
    | inl he => rw [he.1]; exact hvcone
    | inr he => exact omegaConfluentCone_trans root _ u (omega_inCone_step TreeN.zero root v c hvcone) he
  have hL := p3cc_sector_side_coordinate p root A L (p3cc_radial_in_sector p root b) v hv c hc u d hu
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left]
  change coord C (u,d) + -coord L (u,d) = 𝟘
  rw [cutCoordZero p root u d hucone,hL,neg_zero,add_zero]

theorem p3cc_radial_residual_larger_normal (v : OmegaNode TreeN.zero)
    (hv : OmegaSelectedDescendant root B v) : E R (p3boMarkedNormal p v B) = 𝟘 := by
  have hcone := omegaSelectedDescendant_inCone root B v hv
  cases omegaSelectedDescendant_or_sideCone root A v hcone with
  | inl ha =>
    have hz := p3cb_radial_residual_selected_normal p root b v ha
    rw [p3bx_marked_pair_formula] at hz ⊢
    have hsum : SComplex.sumRL (omegaMarkedStarEdges v A) (coord R) =
        SComplex.sumRL (omegaMarkedStarEdges v B) (coord R) := by
      unfold omegaMarkedStarEdges
      rw [SComplex.sumRL_mapL,SComplex.sumRL_mapL]
      apply SComplex.sumRL_sub_carrier (omegaSelectedChildIndices_nodup j)
        (omegaSelectedChildIndices_nodup (TreeN.succ j)) (omegaSelectedChildIndices_step_subset j)
      intro d _ hd
      exact residualSide p root b v ha d hd v d (Or.inl ⟨rfl,rfl⟩)
    rw [← hsum]
    exact hz
  | inr hs =>
    obtain ⟨w,hw,c,hc,hside⟩ := hs
    rw [p3bx_marked_pair_formula]
    have hi : coord R (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) = 𝟘 := by
      obtain ⟨path,hpath⟩ := hside
      rw [← hpath]
      cases path with
      | nil =>
        change coord R (omegaParent TreeN.zero (omegaStep TreeN.zero w c),omegaIncoming TreeN.zero (omegaStep TreeN.zero w c)) = 𝟘
        rw [omegaParent_step,omegaIncoming_step]
        exact residualSide p root b w hw c hc w c (Or.inl ⟨rfl,rfl⟩)
      | cons d path =>
        change coord R (omegaParent TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero (omegaStep TreeN.zero w c) path) d),
          omegaIncoming TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero (omegaStep TreeN.zero w c) path) d)) = 𝟘
        rw [omegaParent_step,omegaIncoming_step]
        exact residualSide p root b w hw c hc _ d (Or.inr ⟨path,rfl⟩)
    have ho : SComplex.sumRL (omegaMarkedStarEdges v B) (coord R) = 𝟘 := by
      apply SComplex.sumRL_eq_zero
      intro f hf
      obtain ⟨d,_,he⟩ := inL_mapL_inv hf
      rw [he]
      exact residualSide p root b w hw c hc v d (Or.inr hside)
    rw [hi,ho,neg_zero,add_zero]

theorem p3cc_radial_residual_larger_closed (Y : H) (hY : P3ccSectorClosure p root B Y) : E R Y = 𝟘 := by
  obtain ⟨ms,hm,hl⟩ := hY
  apply p3f_pair_zero_of_strong_limit p _ Y R hl
  intro n
  unfold p3cbMovesVector
  rw [p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro m hi
  rw [(hm n m hi).2,p3cc_radial_residual_larger_normal p root b m.vertex (hm n m hi).1,mul_zero]

theorem p3cc_radial_nested_pair : E L M = TreeR.ofQ s := by
  have h := p3cc_radial_residual_larger_closed p root b M (p3cc_radial_in_sector p root (TreeN.succ b))
  rw [omegaHaarCompletion_pair_difference_left] at h
  have he := CRing.eq_of_add_neg_eq_zero h
  rw [← he,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm p (r163EdgeUnit p e) M]
  change -𝟙 * coord M e = _
  rw [p3cb_radial_limit_incoming,TreeR.ofQ_neg,neg_mul_neg,one_mul]

theorem p3cc_radial_larger_not_smaller : ¬ P3ccSectorClosure p root A M := by
  intro hm
  let d := TreeN.succ j
  have hd := (omegaSelectedChildIndices_step_new j).2
  have hz := p3cc_sector_side_coordinate p root A M hm root OmegaSelectedDescendant.origin d hd root d (Or.inl ⟨rfl,rfl⟩)
  let a : Child (TreeN.succ (TreeN.succ j)) := ⟨d,TreeN.lt_succ_self d⟩
  have he := p3cb_radial_limit_selected p root (TreeN.succ b) [] a
  change coord M (root,d) = TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ j) TreeN.zero * (𝟙 + -s)) at he
  rw [omegaGeometricVariationProfile_zero,hz] at he
  have hn : s * (𝟙 + -s) = 𝟘 := TreeR.ofQ_injective (he.symm.trans (TreeR.ofQ_zero (K := QStar)).symm)
  exact TField.mul_ne_zero' (ne_zero_of_pos (TOField.inv_pos (omegaNoteArity_positive (TreeN.succ j))))
    (omegaNoteArity_branching_den_ne_zero (TreeN.succ b)) hn

theorem p3cc_radial_sector_noncommuting (PA PB : H → H)
    (ha : PA C = L) (hb : PB C = M)
    (hra : ∀ Y, P3ccSectorClosure p root A (PA Y))
    (hrb : ∀ Y, P3ccSectorClosure p root B (PB Y))
    (hsb : ∀ X Y, E (PB X) Y = E X (PB Y)) : PA (PB C) ≠ PB (PA C) := by
  have hbl : PB L = M := by
    apply omegaHaarCompletion_pair_ext p
    intro Z
    have hz := p3cc_radial_residual_larger_closed p root b (PB Z) (hrb Z)
    rw [omegaHaarCompletion_pair_difference_left] at hz
    calc
      E Z (PB L) = E (PB L) Z := omegaHaarCompletion_pair_comm p Z (PB L)
      _ = E L (PB Z) := hsb L Z
      _ = E C (PB Z) := (CRing.eq_of_add_neg_eq_zero hz).symm
      _ = E (PB C) Z := (hsb C Z).symm
      _ = E Z M := by rw [hb,omegaHaarCompletion_pair_comm p M Z]
  intro h
  have he : PA M = M := by
    rw [hb,ha,hbl] at h
    exact h
  apply p3cc_radial_larger_not_smaller p root b
  rw [← he]
  exact hra M

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.P3ccSectorClosure
#print axioms LocalStar.Rootless.p3cc_sector_side_coordinate
#print axioms LocalStar.Rootless.p3cc_radial_in_sector
#print axioms LocalStar.Rootless.p3cc_radial_residual_larger_normal
#print axioms LocalStar.Rootless.p3cc_radial_residual_larger_closed
#print axioms LocalStar.Rootless.p3cc_radial_nested_pair
#print axioms LocalStar.Rootless.p3cc_radial_larger_not_smaller
#print axioms LocalStar.Rootless.p3cc_radial_sector_noncommuting
