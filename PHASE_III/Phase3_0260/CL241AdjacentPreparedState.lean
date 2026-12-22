import Phase3_0260.CL241AdjacentOrbitPlane
import Phase3_0220.CL218StarOverlap

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentPreparedState
open Energy SComplex AdjacentBalancedSpan MixedChildProjection RootBlockFlowSpan

local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "AddV" => omegaHaarCompletion_add
local notation "U" => r163EdgeUnit
local notation "F" => StarCompression.star
local notation "branch" => omegaStep TreeN.zero

def initialWeight (k : TreeN) (i j : J k) : QStar :=
  omegaFiniteSectorAmplitudeExtend k (fun l => r249Amplitude k i l.idx) j.idx *
    omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙

theorem preparedStateInNativeFlows (u : N) (k d : TreeN) (i : J k) :
    StarCompression.turn u k d (U u (u,i.idx)) =
      AddV u (U u (u,i.idx))
        (S u (omegaRealTwo * TreeR.ofQ (𝟙 + -inv (r249P k)))
          (branchFlow u k (initialWeight k i))) := by
  let e := U u (u,i.idx)
  let v := r249Eval u k [] i
  have he : F u k d e = Z u := childSumEnteringEdgeZero u k d i.idx
  have hp := StarOverlap.edge_projection u k i
  change P u (r249Base u k) e =
    S u (-TreeR.ofQ (𝟙 + -inv (r249P k))) v at hp
  have hv : v = branchFlow u k (initialWeight k i) := by
    unfold v r249Eval branchFlow initialWeight
    exact rootBlockFlowSpan u k _ (r249_amp_balanced k i)
  apply omegaHaarCompletion_pair_ext u
  intro X
  change E u X (StarCompression.turn u k d e) =
    E u X (AddV u e (S u (omegaRealTwo * TreeR.ofQ (𝟙 + -inv (r249P k)))
      (branchFlow u k (initialWeight k i))))
  unfold StarCompression.turn
  rw [he,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_pair_reflection_right,
    omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_zero,hp,← hv]
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
    zero_add,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
    neg_mul,neg_neg,mul_assoc]
  rw [add_comm]


local notation "C" => r164EdgeCoord
local notation "T" => p3ckFlowTail

private theorem unitCoordinateOffChildCone (u : N) (k : TreeN) (i j : J k)
    (f : OmegaOrientedEdge TreeN.zero) (hf : OmegaInCone TreeN.zero (branch u i.idx) f.1) :
    C u (U u (u,j.idx)) f = 𝟘 := by
  apply r163EdgeUnit_pair_distinct
  intro he
  have hh : f.1 = u := congrArg Prod.fst he
  rw [hh] at hf
  exact omega_not_inCone_child_parent TreeN.zero u i.idx hf

private theorem childFlowCoordinate (u : N) (k : TreeN) (i j : J k)
    (f : OmegaOrientedEdge TreeN.zero) (hf : OmegaInCone TreeN.zero (branch u i.idx) f.1) :
    C u (p3ckUnitFlow u (branch u j.idx) k) f =
      TreeR.ofQ (pt i j) * C u (T u (branch u i.idx) k) f := by
  have hh : C u (T u (branch u j.idx) k) f = C u (p3ckUnitFlow u (branch u j.idx) k) f := by
    unfold p3ckFlowTail r164EdgeCoord
    rw [omegaParent_step,omegaIncoming_step,omegaHaarCompletion_pair_difference_left]
    change _ + -C u (U u (u,j.idx)) f = _
    rw [unitCoordinateOffChildCone u k i j f hf,neg_zero,add_zero]
  rw [← hh]
  by_cases h : j = i
  · subst j
    rw [pt_self,TreeR.ofQ_one,one_mul]
  · have hn : ¬ OmegaInCone TreeN.zero (branch u j.idx) f.1 := by
      intro hj
      apply p3ck_equal_depth_cones_disjoint u k ([j] : R248Word k) [i] rfl _ f.1 hj hf
      intro he
      cases he
      exact h rfl
    rw [p3ck_tail_off_cone u (branch u j.idx) k f hn,pt_ne h,TreeR.ofQ_zero,zero_mul]

theorem preparedStateChildConeCoordinate (u : N) (k d : TreeN) (i : J k)
    (f : OmegaOrientedEdge TreeN.zero) (hf : OmegaInCone TreeN.zero (branch u i.idx) f.1) :
    C u (StarCompression.turn u k d (U u (u,i.idx))) f =
      (omegaRealTwo * TreeR.ofQ (𝟙 + -inv (r249P k)) * TreeR.ofQ (initialWeight k i i)) *
        C u (T u (branch u i.idx) k) f := by
  rw [preparedStateInNativeFlows]
  have hsum : C u (branchFlow u k (initialWeight k i)) f =
      TreeR.ofQ (initialWeight k i i) * C u (T u (branch u i.idx) k) f := by
    unfold branchFlow r164EdgeCoord
    rw [omegaHaarCompletion_pair_comm u (p3bFiniteLinearSum u _ _ _),p3b_finite_linear_sum_pair]
    rw [← SComplex.sumRL_pt_mem (Child.nodup_enum _) (Child.mem_enum _ i)
      (fun _ => TreeR.ofQ (initialWeight k i i) * E u (T u (branch u i.idx) k) (U u f))]
    apply SComplex.sumRL_congr
    intro j _
    rw [omegaHaarCompletion_pair_comm u (U u f)]
    change TreeR.ofQ (initialWeight k i j) * C u (p3ckUnitFlow u (branch u j.idx) k) f = _
    rw [childFlowCoordinate u k i j f hf]
    by_cases h : j = i
    · subst j
      rw [pt_self,TreeR.ofQ_one,one_mul,one_mul]
      rfl
    · rw [pt_ne h,TreeR.ofQ_zero,zero_mul,zero_mul,mul_zero]
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left]
  change C u (U u (u,i.idx)) f + _ * C u (branchFlow u k (initialWeight k i)) f = _
  rw [unitCoordinateOffChildCone u k i i f hf,zero_add,hsum]
  simp only [mul_assoc, r164EdgeCoord]

end LocalStar.Rootless.AdjacentPreparedState
