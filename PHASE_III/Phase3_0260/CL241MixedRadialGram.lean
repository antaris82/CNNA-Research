import Phase3_0079.SectorOverlap
import Phase3_0087.RadialFlowTail
import Rootless_Global.G520HaarNestedSectorTransfer

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.MixedRadialGram
open Energy

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "S" => omegaHaarCompletion_scale p
local notation "coord" => r164EdgeCoord p
local notation "e" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "I" => r163EdgeUnit p e
local notation "C" => S (-𝟙) I
local notation "A" => omegaSelectedChildIndices (TreeN.succ b)
local notation "B" n => omegaSelectedChildIndices (TreeN.succ n)
local notation "L" n => p3bzRadialLimit p root n
local notation "R" => D C (L b)
local notation "K" n => ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ n)))
local notation "W" n => p3ckUnitFlow p root n
local notation "T" n => p3ckFlowTail p root n

private theorem mixedCutCoordZero (u : OmegaNode TreeN.zero) (d : TreeN) (hu : OmegaInCone TreeN.zero root u) :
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

private theorem mixedResidualSide (v : OmegaNode TreeN.zero) (hv : OmegaSelectedDescendant root A v)
    (c : TreeN) (hc : ¬ InL c A) (u : OmegaNode TreeN.zero) (d : TreeN)
    (hu : (u = v ∧ d = c) ∨ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) : coord R (u,d) = 𝟘 := by
  have hvcone := omegaSelectedDescendant_inCone root A v hv
  have hucone : OmegaInCone TreeN.zero root u := by
    cases hu with
    | inl he => rw [he.1]; exact hvcone
    | inr he => exact omegaConfluentCone_trans root _ u (omega_inCone_step TreeN.zero root v c hvcone) he
  have hL := p3cc_sector_side_coordinate p root A (L b) (p3cc_radial_in_sector p root b) v hv c hc u d hu
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left]
  change coord C (u,d) + -coord (L b) (u,d) = 𝟘
  rw [mixedCutCoordZero p root u d hucone,hL,neg_zero,add_zero]

theorem mixedResidualNormal (d : TreeN)
    (hsub : ∀ c, InL c A → InL c (B d)) (v : OmegaNode TreeN.zero)
    (hv : OmegaSelectedDescendant root (B d) v) : E R (p3boMarkedNormal p v (B d)) = 𝟘 := by
  have hcone := omegaSelectedDescendant_inCone root (B d) v hv
  cases omegaSelectedDescendant_or_sideCone root A v hcone with
  | inl ha =>
    have hz := p3cb_radial_residual_selected_normal p root b v ha
    rw [p3bx_marked_pair_formula] at hz ⊢
    have hsum : SComplex.sumRL (omegaMarkedStarEdges v A) (coord R) =
        SComplex.sumRL (omegaMarkedStarEdges v (B d)) (coord R) := by
      unfold omegaMarkedStarEdges
      rw [SComplex.sumRL_mapL,SComplex.sumRL_mapL]
      apply SComplex.sumRL_sub_carrier (omegaSelectedChildIndices_nodup (TreeN.succ b))
        (omegaSelectedChildIndices_nodup (TreeN.succ d)) hsub
      intro d _ hd
      exact mixedResidualSide p root b v ha d hd v d (Or.inl ⟨rfl,rfl⟩)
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
        exact mixedResidualSide p root b w hw c hc w c (Or.inl ⟨rfl,rfl⟩)
      | cons d path =>
        change coord R (omegaParent TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero (omegaStep TreeN.zero w c) path) d),
          omegaIncoming TreeN.zero (omegaStep TreeN.zero (omegaDescend TreeN.zero (omegaStep TreeN.zero w c) path) d)) = 𝟘
        rw [omegaParent_step,omegaIncoming_step]
        exact mixedResidualSide p root b w hw c hc _ d (Or.inr ⟨path,rfl⟩)
    have ho : SComplex.sumRL (omegaMarkedStarEdges v (B d)) (coord R) = 𝟘 := by
      apply SComplex.sumRL_eq_zero
      intro f hf
      obtain ⟨d,_,he⟩ := inL_mapL_inv hf
      rw [he]
      exact mixedResidualSide p root b w hw c hc v d (Or.inr hside)
    rw [hi,ho,neg_zero,add_zero]

theorem mixedResidualClosed (d : TreeN)
    (hsub : ∀ c, InL c A → InL c (B d)) (Y : H) (hY : P3ccSectorClosure p root (B d) Y) : E R Y = 𝟘 := by
  obtain ⟨ms,hm,hl⟩ := hY
  apply p3f_pair_zero_of_strong_limit p _ Y R hl
  intro n
  unfold p3cbMovesVector
  rw [p3b_finite_linear_sum_pair]
  apply SComplex.sumRL_eq_zero
  intro m hi
  rw [(hm n m hi).2,mixedResidualNormal p root b d hsub m.vertex (hm n m hi).1,mul_zero]

theorem mixedUnitFlow (d : TreeN) (hsub : ∀ c, InL c A → InL c (B d)) :
    E (W b) (W d) = ofQ (inv (K d)) := by
  have h₀ : E (W b) (L d) = 𝟘 := by
    unfold p3ckUnitFlow
    rw [omegaHaarCompletion_pair_scale_left,
      mixedResidualClosed p root b d hsub (L d) (p3cc_radial_in_sector p root d),mul_zero]
  have h₁ : E (W b) I = 𝟙 := p3ck_unit_flow_incoming p root b
  change E (W b) (S (ofQ (-inv (K d))) (D C (L d))) = _
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,h₀,h₁,neg_zero,add_zero,mul_one,ofQ_neg,neg_mul_neg,mul_one]

theorem mixedTail (d : TreeN) (hsub : ∀ c, InL c A → InL c (B d)) :
    E (T b) (T d) = ofQ (inv (K d) + -𝟙) := by
  have h₀ : E (W b) I = 𝟙 := p3ck_unit_flow_incoming p root b
  have h₁ : E I (W d) = 𝟙 :=
    (omegaHaarCompletion_pair_comm p I (W d)).trans (p3ck_unit_flow_incoming p root d)
  unfold p3ckFlowTail
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right p (W b) (W d) I,
    omegaHaarCompletion_pair_difference_right p I (W d) I,
    mixedUnitFlow p root b d hsub,h₀,h₁,r163EdgeUnit_pair_self,add_neg_cancel,neg_zero,add_zero,
    ofQ_add,ofQ_neg,ofQ_one]


private theorem tailScalar (d : TreeN) :
    inv (K d) + -𝟙 = inv (omegaNoteArity (TreeN.succ d) + -𝟙) := by
  let q := omegaNoteArity (TreeN.succ d)
  let t := q + -𝟙
  have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero _
  have ht : t ≠ 𝟘 := by
    change ((𝟙 : QStar) + natCast (TreeN.succ d)) + -𝟙 ≠ 𝟘
    rw [add_comm (𝟙 : QStar),add_assoc,add_neg_cancel,add_zero]
    exact TField.natCast_succ_ne_zero d
  have hkt : (K d) * q = t := by
    change ((𝟙 : QStar) + -inv q) * q = q + -𝟙
    rw [right_distrib,one_mul,neg_mul,LocalStar.inv_mul_self hq]
  have hkm : (K d) * (q * inv t) = 𝟙 := by
    rw [← mul_assoc,hkt,LocalStar.mul_inv_self ht]
  have h := LocalStar.eq_inv_mul_of_mul_eq (omegaNoteArity_branching_den_ne_zero d) hkm
  rw [mul_one] at h
  have hq' : q = t + 𝟙 := by
    dsimp only [t]
    rw [add_assoc,neg_add_cancel,add_zero]
  rw [← h]
  rw [congrArg (fun z : QStar => z * inv t + -𝟙) hq']
  rw [right_distrib,LocalStar.mul_inv_self ht,one_mul,add_comm (𝟙 : QStar),add_assoc,add_neg_cancel,add_zero]

theorem orderedTailGram (d : TreeN) (hbd : TreeN.PathLE b d) :
    E (T b) (T d) = ofQ (inv (omegaNoteArity (TreeN.succ d) + -𝟙)) := by
  have hsub : ∀ c, InL c A → InL c (B d) := by
    intro c hc
    exact (omegaSelectedChildIndices_mem_iff _ _).mpr
      (TreeN.lt_of_lt_of_le ((omegaSelectedChildIndices_mem_iff _ _).mp hc)
        (TreeN.PathLE.succ_le UnitChild.only UnitChild.only
          (TreeN.PathLE.succ_le UnitChild.only UnitChild.only hbd)))
  rw [mixedTail p root b d hsub,tailScalar]


theorem mixedTailFixedByLarger (d : TreeN) (hsub : ∀ c, InL c A → InL c (B d)) :
    omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root d) (D (T b) (T d)) =
      D (T b) (T d) := by
  have he : D (T b) (T d) = D (W b) (W d) := by
    apply omegaHaarCompletion_pair_ext p
    intro Z
    unfold p3ckFlowTail
    rw [omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right p Z (W b) I,
      omegaHaarCompletion_pair_difference_right p Z (W d) I,
      omegaHaarCompletion_pair_difference_right p Z (W b) (W d),
      CRing.sub_sub_sub_cancel]
  rw [he]
  apply p3cg_zero_incoming_annihilator_fixed
  · intro f hf
    have hs : ¬ P3cgSectorEdge root b f := by
      intro h
      apply hf
      cases h with
      | inl hi => exact Or.inl hi
      | inr hc =>
        obtain ⟨n,hn⟩ := hc
        obtain ⟨w,c,_,rfl⟩ := omegaSectorEdgeCut_member TreeN.zero root _ n f hn
        apply Or.inr
        exact p3cg_selected_outgoing_cut root d _ _
          (omegaSelectedDescendant_mono_labels root _ _ hsub _
            (omegaRegularSectorNode_selected root (TreeN.succ b) w))
          (hsub c.idx (inL_mapL Child.idx (Child.mem_enum _ c)))
    unfold r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left]
    change coord (W b) f + -coord (W d) f = 𝟘
    rw [p3ck_unit_flow_supported p root b f hs,p3ck_unit_flow_supported p root d f hf,neg_zero,add_zero]
  · intro v hv
    rw [omegaHaarCompletion_pair_difference_left]
    have ha := p3ck_unit_flow_annihilator p root d v hv
    change E (W b) (p3boMarkedNormal p v (B d)) +
      -E (W d) (p3boMarkedNormal p v (B d)) = 𝟘
    rw [ha]
    unfold p3ckUnitFlow
    rw [omegaHaarCompletion_pair_scale_left,mixedResidualNormal p root b d hsub v hv,mul_zero,neg_zero,add_zero]
  · unfold r164EdgeCoord
    rw [omegaHaarCompletion_pair_difference_left]
    change coord (W b) e + -coord (W d) e = 𝟘
    rw [p3ck_unit_flow_incoming p root b,p3ck_unit_flow_incoming p root d,add_neg_cancel]


local notation "P" n => omegaHaarCompletion_reminimize p (OmegaHaarAnchorIndex.mk root n)
local notation "O" => omegaHaarCompletion_zero p

theorem ownProjectionTailZero : (P b) (T b) = O := by
  have hi : (P b) I = O := by
    apply omegaHaarCompletion_pair_ext p
    intro Z
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right]
    change coord ((P b) Z) e = 𝟘
    rw [r164EdgeCoord_drop]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero p _ Z e
      (fun n => p3ce_incoming_not_in_cut root b n)
  unfold p3ckFlowTail p3ckUnitFlow
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    p3cg_residual_kernel,omegaHaarCompletion_scale_zeroVector,hi]
  exact (omegaHaarCompletion_difference_zero_iff p O O).mpr rfl

theorem largerProjectionOfTail (d : TreeN) (hsub : ∀ c, InL c A → InL c (B d)) :
    (P d) (T b) = D (T b) (T d) := by
  have h := mixedTailFixedByLarger p root b d hsub
  rw [omegaHaarCompletion_reminimize_difference,ownProjectionTailZero] at h
  apply omegaHaarCompletion_pair_ext p
  intro Z
  rw [← h,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem smallerProjectionOfTail (d : TreeN) (hbd : TreeN.PathLE b d) :
    (P b) (T d) = O := by
  have h : OmegaHaarAnchorLE (OmegaHaarAnchorIndex.mk root b) (OmegaHaarAnchorIndex.mk root d) :=
    ⟨hbd,OmegaSelectedWordReach.origin⟩
  rw [← omegaHaarCompletion_reminimize_nested_down p _ _ h (T d),
    ownProjectionTailZero,omegaHaarCompletion_reminimize_zero]

end
end LocalStar.Rootless.MixedRadialGram
