import Phase3_0260.CL241MixedChildProjection
import Phase3_0134.RootShell

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.ParentRootReduction
open Energy SComplex MixedChildProjection MixedRadialGram PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "U" => r163EdgeUnit
local notation "T" => p3ckFlowTail
local notation "J" k => Child (r248Arity k)
local notation "coord" => r164EdgeCoord

theorem projectedUniformRowZero (u : N) (k : TreeN) :
    P u (r249Base u k)
      (p3bFiniteLinearSum u (Child.enum (r248Arity k)) (fun i => U u (u,i.idx)) (fun _ => 𝟙)) = Z u := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,p3b_finite_linear_sum_pair]
  let Y := P u (r249Base u k) X
  let e := (omegaParent TreeN.zero u,omegaIncoming TreeN.zero u)
  have hi : coord u Y e = 𝟘 := by
    rw [r164EdgeCoord_drop]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero u _ X e (fun n => p3ce_incoming_not_in_cut u k n)
  have h := p3cf_reminimize_kirchhoff u (r249Base u k) X u
  unfold omegaRealSelectedNodeKirchhoff r241SectorInput at h
  rw [omegaPinnedRealRebase_edgeDrop,← r164EdgeCoord_drop,hi] at h
  rw [omegaSelectedChildIndices,SComplex.sumRL_mapL] at h
  rw [h]
  apply sumRL_congr
  intro j _
  rw [omegaPinnedRealRebase_edgeDrop,← r164EdgeCoord_drop,one_mul]
  rfl

theorem parentImageFromRootPair (u : N) (k d : TreeN) (i : J k)
    (hkd : TreeN.PathLE k d) (c : TreeR QStar)
    (hroot : ∀ (A : TreeN → QStar), FinSum.sumC (r248Arity k) (fun j => A j.idx) = 𝟘 →
      E u (T u (omegaStep TreeN.zero u i.idx) d) (r249Block u k [] A) =
        c * E u (U u (u,i.idx)) (r249Block u k [] A)) :
    P u (r249Base u k) (T u (omegaStep TreeN.zero u i.idx) d) =
      S u c (P u (r249Base u k) (U u (u,i.idx))) := by
  let Q := r249Base u k
  let F := T u (omegaStep TreeN.zero u i.idx) d
  let R := U u (u,i.idx)
  let Y := D u (P u Q F) (S u c (P u Q R))
  apply (omegaHaarCompletion_difference_zero_iff u _ _).mp
  change Y = Z u
  apply p3dot_root_shell_separating u k Y
  · unfold Y
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_idem]
  · intro j
    have h : OmegaHaarAnchorLE (r249Deep u k k [j]) Q :=
      ⟨TreeN.le_refl _,OmegaSelectedWordReach.next u OmegaSelectedWordReach.origin j⟩
    have hrow : P u (r249Deep u k k [j]) R = Z u := by
      unfold R
      apply p3dr_omitted_edge_unit
      intro n hn
      exact omega_not_inCone_child_parent TreeN.zero u j.idx (r227_cut_parent_in_cone _ _ n _ hn)
    unfold Y
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
      childOfParentImageOfWideTailZero u k d i j hkd,
      omegaHaarCompletion_reminimize_nested_down u _ _ h,hrow,omegaHaarCompletion_scale_zeroVector]
    exact (omegaHaarCompletion_difference_zero_iff u _ _).mpr rfl
  · intro A hA
    unfold Y
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint,
      r228_block_fixed, hroot A hA,add_neg_cancel]


theorem wideTailPairsWithBranchFlow (u : N) (k d i j : TreeN) (hkd : TreeN.PathLE k d) :
    E u (T u (omegaStep TreeN.zero u i) d) (p3ckUnitFlow u (omegaStep TreeN.zero u j) k) =
      TreeR.ofQ (pt j i) * TreeR.ofQ (inv (omegaNoteArity (TreeN.succ d) + -𝟙)) := by
  let v := omegaStep TreeN.zero u j
  let W := p3ckUnitFlow u v k
  let X := T u (omegaStep TreeN.zero u i) d
  have hX : E u X (U u (u,j)) = 𝟘 :=
    p3ck_tail_off_cone u (omegaStep TreeN.zero u i) d (u,j)
      (omega_not_inCone_child_parent TreeN.zero u i)
  have hY : E u X (T u v k) = E u X W := by
    unfold p3ckFlowTail
    rw [omegaParent_step,omegaIncoming_step,omegaHaarCompletion_pair_difference_right,hX,neg_zero,add_zero]
  rw [← hY]
  by_cases h : i = j
  · subst j
    rw [pt_self,ofQ_one,one_mul,omegaHaarCompletion_pair_comm]
    exact orderedTailGram u (omegaStep TreeN.zero u i) k d hkd
  · rw [pt_ne h,ofQ_zero,zero_mul]
    exact siblingTailPair u u d k i j h


theorem rowEdgePairsWithBranchFlow (u : N) (k i j : TreeN) :
    E u (U u (u,i)) (p3ckUnitFlow u (omegaStep TreeN.zero u j) k) =
      TreeR.ofQ (pt j i) := by
  let v := omegaStep TreeN.zero u j
  let W := p3ckUnitFlow u v k
  have ht : E u (T u v k) (U u (u,i)) = 𝟘 :=
    p3ck_tail_off_cone u v k (u,i) (omega_not_inCone_child_parent TreeN.zero u j)
  unfold p3ckFlowTail at ht
  rw [omegaParent_step,omegaIncoming_step,omegaHaarCompletion_pair_difference_left] at ht
  rw [omegaHaarCompletion_pair_comm u (U u (u,i)) W,CRing.eq_of_add_neg_eq_zero ht]
  by_cases h : i = j
  · subst j
    rw [pt_self,TreeR.ofQ_one,r163EdgeUnit_pair_self]
  · have he : (u,j) ≠ (u,i) := fun hg => h (congrArg Prod.snd hg).symm
    rw [r163EdgeUnit_pair_distinct u _ _ (fun hh => he hh.symm),pt_ne h,TreeR.ofQ_zero]

theorem wideTailPairsWithFlowSum (u : N) (k d : TreeN) (i : J k)
    (hkd : TreeN.PathLE k d) (a : (J k) → TreeR QStar) :
    let X := p3bFiniteLinearSum u (Child.enum (r248Arity k))
      (fun j => p3ckUnitFlow u (omegaStep TreeN.zero u j.idx) k) a
    E u (T u (omegaStep TreeN.zero u i.idx) d) X =
      TreeR.ofQ (inv (omegaNoteArity (TreeN.succ d) + -𝟙)) * E u (U u (u,i.idx)) X := by
  dsimp only
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,← SComplex.sumRL_mul_left]
  apply SComplex.sumRL_congr
  intro j _
  rw [wideTailPairsWithBranchFlow u k d i.idx j.idx hkd,rowEdgePairsWithBranchFlow]
  rw [mul_comm (TreeR.ofQ (pt j.idx i.idx)),← mul_assoc, mul_comm (a j), mul_assoc]


theorem rootBlockSelectedEdge (u : N) (k : TreeN) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity k) (fun c => A c.idx) = 𝟘)
    (w : R248Word k) (j : J k) :
    coord u (r249Block u k [] A) (omegaSelectedPrimitiveEdge TreeN.zero u w j) =
      TreeR.ofQ (omegaFiniteSectorAmplitudeExtend k (fun c => A c.idx)
        (omegaSectorFirst (ArityEmbedding.wordOmega (j::w))) *
          omegaSectorLevelDrop (TreeN.succ k) (Word.depth w) 𝟙) := by
  let f := omegaSelectedPrimitiveEdge TreeN.zero u w j
  let g := omegaShiftedHaarMode (TreeN.succ k) u (omegaFiniteSectorAmplitudeExtend k (fun c => A c.idx))
  rw [r164EdgeCoord_drop]
  change omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned u (r249Block u k [] A)).potential f = _
  have h (v : N) : (omegaHaarNamedEnergyCompletion_pinned u (r249Block u k [] A)).potential v =
      TreeR.ofQ (g v) + -TreeR.ofQ (g u) := by
    unfold r249Block r228Block
    refine (r228_finite_pinned_at u (r249Base u k) _ _ v).trans ?_
    unfold r228BlockPot
    rw [r228_blockLift k u [] A hA]
    rfl
  unfold omegaRealEdgeDrop
  rw [h,h,CRing.add_sub_add_right,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  apply congrArg TreeR.ofQ
  change omegaEdgeDrop TreeN.zero g f = _
  exact omegaShiftedHaarMode_selected_drop (TreeN.succ k) u _ TreeZ.zeroZ TreeN.one (TreeN.succ_ne_zero _) w j


theorem parentImageCoefficientOfRootSpan (u : N) (k d : TreeN) (i : J k)
    (hkd : TreeN.PathLE k d)
    (hspan : ∀ A : TreeN → QStar, FinSum.sumC (r248Arity k) (fun j => A j.idx) = 𝟘 →
      ∃ a : (J k) → TreeR QStar, r249Block u k [] A =
        p3bFiniteLinearSum u (Child.enum (r248Arity k))
          (fun j => p3ckUnitFlow u (omegaStep TreeN.zero u j.idx) k) a) :
    P u (r249Base u k) (T u (omegaStep TreeN.zero u i.idx) d) =
      S u (TreeR.ofQ (inv (omegaNoteArity (TreeN.succ d) + -𝟙)))
        (P u (r249Base u k) (U u (u,i.idx))) := by
  apply parentImageFromRootPair u k d i hkd
  intro A hA
  obtain ⟨a,ha⟩ := hspan A hA
  rw [ha]
  exact wideTailPairsWithFlowSum u k d i hkd a


theorem rootBlockDropRadial (k n : TreeN) :
    omegaSectorLevelDrop (TreeN.succ k) (TreeN.succ n) 𝟙 =
      omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙 *
        omegaGeometricVariationProfile (TreeN.succ k) n := by
  induction n with
  | nil =>
    change omegaSectorLevelDrop (TreeN.succ k) (TreeN.succ TreeN.zero) 𝟙 =
      omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙 * omegaGeometricVariationProfile (TreeN.succ k) TreeN.zero
    rw [omegaSectorLevelDrop_succ,omegaGeometricVariationProfile_zero,mul_comm]
  | cons c n ih =>
    cases c
    change omegaSectorLevelDrop (TreeN.succ k) (TreeN.succ (TreeN.succ n)) 𝟙 = _
    rw [omegaSectorLevelDrop_succ,ih]
    change inv (omegaNoteArity (TreeN.succ k)) *
      (omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙 * omegaGeometricVariationProfile (TreeN.succ k) n) =
      omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙 *
        omegaGeometricVariationProfile (TreeN.succ k) (TreeN.succ n)
    rw [omegaGeometricVariationProfile_succ,mul_left_comm]

end LocalStar.Rootless.ParentRootReduction

