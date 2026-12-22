import Phase3_0260.CL241ParentRootReduction

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.RootBlockFlowSpan
open Energy SComplex MixedChildProjection MixedRadialGram ParentRootReduction PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "coord" => r164EdgeCoord
local notation "U" => r163EdgeUnit
local notation "E" => omegaHaarCompletion_pair
local notation "T" => p3ckFlowTail
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "node" => omegaSelectedWordNode TreeN.zero
local notation "edge" => omegaSelectedPrimitiveEdge TreeN.zero
local notation "branch" => omegaStep TreeN.zero
local notation "W[" u "," k "," i "]" => p3ckUnitFlow u (branch u (Child.idx i)) k

private theorem branchEdge (u : N) (k : TreeN) (i j : J k) (v : R248Word k) :
    edge (branch u i.idx) v j = edge u (appL v [i]) j := by
  unfold omegaSelectedPrimitiveEdge
  rw [omegaSelectedWordNode_appL]
  rfl

private theorem supportToRoot (u : N) (k : TreeN) (i : J k) (f : OmegaOrientedEdge TreeN.zero)
    (h : P3cgSectorEdge (branch u i.idx) k f) :
    ∃ n, InL f (omegaSectorEdgeCut TreeN.zero u (r248Arity k) n) := by
  cases h with
  | inl he =>
    rw [omegaParent_step,omegaIncoming_step] at he
    rw [he]
    exact ⟨TreeN.succ TreeN.zero,omegaSectorEdgeCut_contains TreeN.zero u _ _ [] i (TreeN.lt_succ_self _)⟩
  | inr h =>
    obtain ⟨n,hn⟩ := h
    obtain ⟨v,j,_,he⟩ := omegaSectorEdgeCut_member _ _ _ _ _ hn
    rw [he,branchEdge]
    exact ⟨TreeN.succ (Word.depth (appL v [i])),omegaSectorEdgeCut_contains TreeN.zero u _ _ _ j (TreeN.lt_succ_self _)⟩

private theorem deeperEdgeNotRow (u : N) (k : TreeN) (i j l : J k) (w : R248Word k) :
    edge u (appL w [i]) j ≠ (u,l.idx) := by
  intro h
  have hw : appL w [i] = [] :=
    omegaSelectedWordNode_injective _ u _ [] (congrArg Prod.fst h)
  have hd := congrArg Word.depth hw
  rw [WordAlg.depth_appL] at hd
  change Word.depth w + TreeN.one = TreeN.zero at hd
  rw [TreeN.add_one] at hd
  exact TreeN.succ_ne_zero _ hd

private theorem branchRowCoord (u : N) (k : TreeN) (i j : J k) :
    coord u W[u,k,i] (edge u ([] : R248Word k) j) = TreeR.ofQ (pt j i) := by
  change coord u W[u,k,i] (u,j.idx) = _
  rw [show coord u W[u,k,i] (u,j.idx) = E u (U u (u,j.idx)) W[u,k,i] from
    omegaHaarCompletion_pair_comm u _ _]
  rw [rowEdgePairsWithBranchFlow]
  by_cases h : j = i
  · subst i
    rw [pt_self,pt_self]
  · have hh : i.idx ≠ j.idx := fun hi => h (Child.ext hi.symm)
    rw [pt_ne (Ne.symm h),pt_ne (Ne.symm hh)]

private theorem branchDeepCoord (u : N) (k : TreeN) (i j l : J k) (w : R248Word k) :
    coord u W[u,k,i] (edge u (appL w [l]) j) =
      TreeR.ofQ (pt l i) * TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ k) (Word.depth w)) := by
  by_cases h : i = l
  · subst i
    rw [pt_self,TreeR.ofQ_one,one_mul]
    have ht := p3ck_tail_selected u (branch u l.idx) k w j
    rw [branchEdge] at ht
    unfold p3ckFlowTail r164EdgeCoord at ht
    rw [omegaParent_step,omegaIncoming_step,omegaHaarCompletion_pair_difference_left,
      r163EdgeUnit_pair_distinct _ _ _ (deeperEdgeNotRow u k l j l w),neg_zero,add_zero] at ht
    exact ht
  · rw [pt_ne h,TreeR.ofQ_zero,zero_mul]
    apply p3ck_unit_flow_supported
    intro hs
    cases hs with
    | inl he =>
      rw [omegaParent_step,omegaIncoming_step] at he
      exact deeperEdgeNotRow u k l j i w he
    | inr hh =>
      obtain ⟨n,hn⟩ := hh
      obtain ⟨v,c,_,he⟩ := omegaSectorEdgeCut_member _ _ _ _ _ hn
      rw [branchEdge] at he
      have hw := (omegaSelectedPrimitiveEdge_injective TreeN.zero u _ _ _ _ he).1
      have hh := congrArg (fun t => omegaSectorFirst (ArityEmbedding.wordOmega t)) hw
      change omegaSectorFirst (ArityEmbedding.wordOmega (appL w (l::[]))) =
        omegaSectorFirst (ArityEmbedding.wordOmega (appL v (i::[]))) at hh
      rw [omegaSectorFirst_wordOmega_suffix,omegaSectorFirst_wordOmega_suffix] at hh
      exact h (Child.ext hh.symm)

private theorem edgeSumCoord (u : N) (k : TreeN) (a : (J k) → TreeR QStar) (f : OmegaOrientedEdge TreeN.zero) :
    coord u (p3bFiniteLinearSum u (Child.enum (r248Arity k)) (fun i => W[u,k,i]) a) f =
      sumRL (Child.enum (r248Arity k)) (fun i => a i * coord u W[u,k,i] f) := by
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_comm u (p3bFiniteLinearSum u _ _ _), p3b_finite_linear_sum_pair]
  apply sumRL_congr
  intro i _
  rw [omegaHaarCompletion_pair_comm u (U u f)]

theorem rootBlockFlowSpan (u : N) (k : TreeN) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity k) (fun j => A j.idx) = 𝟘) :
    r249Block u k [] A = p3bFiniteLinearSum u (Child.enum (r248Arity k))
      (fun i => W[u,k,i])
      (fun i => TreeR.ofQ (omegaFiniteSectorAmplitudeExtend k (fun j => A j.idx) i.idx *
        omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙)) := by
  let a := fun i : J k => TreeR.ofQ (omegaFiniteSectorAmplitudeExtend k (fun j => A j.idx) i.idx *
    omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙)
  change r249Block u k [] A = p3bFiniteLinearSum u _ _ a
  apply r164EdgeCoord_ext
  intro f
  rw [edgeSumCoord]
  let n := TreeN.succ (Word.depth (omegaModeRelativeWord u f.1))
  let C := omegaSectorEdgeCut TreeN.zero u (r248Arity k)
  cases hf : memB f (C n) with
  | false =>
    have hcut : ∀ m, ¬ InL f (C m) := fun m hm =>
      (memB_false_iff f (C n)).mp hf (p3cf_cut_canonical_bound u k f m hm)
    have hzero : coord u (r249Block u k [] A) f = 𝟘 := by
      change coord u (r228Block u (r249Base u k) [] A) f = 𝟘
      rw [← r228_block_fixed u (r249Base u k) [] A,r164EdgeCoord_drop]
      exact omegaHaarCompletion_reminimize_omittedEdge_zero u _ _ f hcut
    rw [hzero]
    symm
    apply sumRL_eq_zero
    intro i _
    rw [p3ck_unit_flow_supported u (branch u i.idx) k f
      (fun h => by obtain ⟨m,hm⟩ := supportToRoot u k i f h; exact hcut m hm),mul_zero]
  | true =>
    obtain ⟨w,j,_,he⟩ := omegaSectorEdgeCut_member _ _ _ _ _ ((memB_iff f (C n)).mp hf)
    subst f
    rw [rootBlockSelectedEdge u k A hA]
    cases r228_word_empty_or_suffix w with
    | inl he =>
      subst w
      change a j = _
      rw [← sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ j) (fun _ => a j)]
      apply sumRL_congr
      intro i _
      rw [branchRowCoord,mul_comm (a i)]
      by_cases hi : j = i
      · subst i; rfl
      · rw [pt_ne (Ne.symm hi),TreeR.ofQ_zero,zero_mul,zero_mul]
    | inr h =>
      obtain ⟨v,l,he⟩ := h
      subst w
      change TreeR.ofQ (omegaFiniteSectorAmplitudeExtend k (fun j => A j.idx)
        (omegaSectorFirst (ArityEmbedding.wordOmega (appL (j::v) [l]))) *
        omegaSectorLevelDrop (TreeN.succ k) (Word.depth (appL v [l])) 𝟙) = _
      rw [omegaSectorFirst_wordOmega_suffix,WordAlg.depth_appL]
      change TreeR.ofQ (omegaFiniteSectorAmplitudeExtend k (fun j => A j.idx) l.idx *
        omegaSectorLevelDrop (TreeN.succ k) (Word.depth v + TreeN.one) 𝟙) = _
      rw [TreeN.add_one,rootBlockDropRadial,← mul_assoc,TreeR.ofQ_mul]
      change a l * TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ k) (Word.depth v)) = _
      rw [← sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ l)
        (fun _ => a l * TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ k) (Word.depth v)))]
      apply sumRL_congr
      intro i _
      rw [branchDeepCoord]
      by_cases hi : l = i
      · subst i
        rw [pt_self,TreeR.ofQ_one,one_mul,one_mul]
      · rw [pt_ne (Ne.symm hi),TreeR.ofQ_zero,zero_mul,zero_mul,mul_zero]

theorem parentProjectsWideTail (u : N) (k d : TreeN) (i : J k) (hkd : TreeN.PathLE k d) :
    P u (r249Base u k) (T u (branch u i.idx) d) =
      S u (TreeR.ofQ (inv (omegaNoteArity (TreeN.succ d) + -𝟙)))
        (P u (r249Base u k) (U u (u,i.idx))) := by
  apply parentImageCoefficientOfRootSpan u k d i hkd
  intro A hA
  exact ⟨fun i => TreeR.ofQ (omegaFiniteSectorAmplitudeExtend k (fun j => A j.idx) i.idx *
    omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙), rootBlockFlowSpan u k A hA⟩

theorem parentPairWideTail (u : N) (k d : TreeN) (i : J k) (hkd : TreeN.PathLE k d) (X : H u) :
    E u (P u (r249Base u k) X) (T u (branch u i.idx) d) =
      TreeR.ofQ (inv (omegaNoteArity (TreeN.succ d) + -𝟙)) *
        E u (P u (r249Base u k) X) (U u (u,i.idx)) := by
  rw [omegaHaarCompletion_reminimize_selfAdjoint, parentProjectsWideTail u k d i hkd,
    omegaHaarCompletion_pair_scale_right,← omegaHaarCompletion_reminimize_selfAdjoint]

theorem parentProjectsUniformWideTailZero (u : N) (k d : TreeN) (hkd : TreeN.PathLE k d) :
    P u (r249Base u k) (p3bFiniteLinearSum u (Child.enum (r248Arity k))
      (fun i => T u (branch u i.idx) d) (fun _ => 𝟙)) = omegaHaarCompletion_zero u := by
  let L := Child.enum (r248Arity k)
  let Y := p3bFiniteLinearSum u L (fun i => U u (u,i.idx)) (fun _ => 𝟙)
  let c := TreeR.ofQ (inv (omegaNoteArity (TreeN.succ d) + -𝟙))
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,
    p3b_finite_linear_sum_pair]
  change sumRL L (fun i => (𝟙 : TreeR QStar) * E u (P u (r249Base u k) X) (T u (branch u i.idx) d)) = 𝟘
  calc
    _ = c * E u (P u (r249Base u k) X) Y := by
      unfold Y
      rw [p3b_finite_linear_sum_pair,← sumRL_mul_left]
      apply sumRL_congr
      intro i _
      rw [parentPairWideTail u k d i hkd X,one_mul,one_mul]
    _ = 𝟘 := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint]
      have hY : P u (r249Base u k) Y = omegaHaarCompletion_zero u := projectedUniformRowZero u k
      rw [hY,omegaHaarCompletion_pair_zero_right,mul_zero]


theorem radialTailSplitsAtChildren (u : N) (k : TreeN) :
    T u u k = p3bFiniteLinearSum u (Child.enum (r248Arity k)) (fun i => W[u,k,i])
      (fun _ => TreeR.ofQ (inv (omegaNoteArity (TreeN.succ k)))) := by
  let c := TreeR.ofQ (inv (omegaNoteArity (TreeN.succ k)))
  apply r164EdgeCoord_ext
  intro f
  rw [edgeSumCoord]
  let n := TreeN.succ (Word.depth (omegaModeRelativeWord u f.1))
  let C := omegaSectorEdgeCut TreeN.zero u (r248Arity k)
  cases hf : memB f (C n) with
  | false =>
    have hcut : ∀ m, ¬ InL f (C m) := fun m hm =>
      (memB_false_iff f (C n)).mp hf (p3cf_cut_canonical_bound u k f m hm)
    rw [p3ck_tail_off_cut u u k f hcut]
    symm
    apply sumRL_eq_zero
    intro i _
    rw [p3ck_unit_flow_supported u (branch u i.idx) k f
      (fun h => by obtain ⟨m,hm⟩ := supportToRoot u k i f h; exact hcut m hm),mul_zero]
  | true =>
    obtain ⟨w,j,_,he⟩ := omegaSectorEdgeCut_member _ _ _ _ _ ((memB_iff f (C n)).mp hf)
    subst f
    rw [p3ck_tail_selected]
    cases r228_word_empty_or_suffix w with
    | inl he =>
      subst w
      change TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ k) TreeN.zero) = _
      rw [omegaGeometricVariationProfile_zero]
      change c = _
      rw [← sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ j) (fun _ => c)]
      apply sumRL_congr
      intro i _
      rw [branchRowCoord,mul_comm c]
    | inr h =>
      obtain ⟨v,l,he⟩ := h
      subst w
      rw [WordAlg.depth_appL]
      change TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ k) (Word.depth v + TreeN.one)) = _
      rw [TreeN.add_one,omegaGeometricVariationProfile_succ,TreeR.ofQ_mul]
      change c * TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ k) (Word.depth v)) = _
      rw [← sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ l)
        (fun _ => c * TreeR.ofQ (omegaGeometricVariationProfile (TreeN.succ k) (Word.depth v)))]
      apply sumRL_congr
      intro i _
      rw [branchDeepCoord,mul_left_comm]

end LocalStar.Rootless.RootBlockFlowSpan
