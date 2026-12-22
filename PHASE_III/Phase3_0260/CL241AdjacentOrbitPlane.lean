import Phase3_0260.CL241AdjacentBalancedSpan
import Phase3_0220.CL218StarCompression

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentOrbitPlane
open Energy SComplex AdjacentBalancedSpan MixedChildProjection

local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => r163EdgeUnit
local notation "T" => p3ckFlowTail
local notation "F" => StarCompression.star
local notation "branch" => omegaStep TreeN.zero

private theorem starDifference (u : N) (k d : TreeN) (X Y : H u) :
    F u k d (D u X Y) = D u (F u k d X) (F u k d Y) := by
  apply omegaHaarCompletion_pair_ext u
  intro V
  rw [← StarCompression.star_pair,omegaHaarCompletion_pair_difference_right,
    StarCompression.star_pair,StarCompression.star_pair,omegaHaarCompletion_pair_difference_right]

set_option maxHeartbeats 1000000 in
private theorem starBranch (u : N) (k d : TreeN) (i : J k)
    (hsub : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ k)) →
      InL c (omegaSelectedChildIndices (TreeN.succ d))) :
    F u k d (p3ckUnitFlow u (branch u i.idx) k) =
      D u (T u (branch u i.idx) k) (T u (branch u i.idx) d) := by
  have ht : F u k d (T u (branch u i.idx) k) =
      D u (T u (branch u i.idx) k) (T u (branch u i.idx) d) := childSumTail u k k d i hsub
  have hz : F u k d (U u (u,i.idx)) = Z u := childSumEnteringEdgeZero u k d i.idx
  have hTail : T u (branch u i.idx) k =
      D u (p3ckUnitFlow u (branch u i.idx) k) (U u (u,i.idx)) := by
    unfold p3ckFlowTail
    rw [omegaParent_step,omegaIncoming_step]
  have hRecover : F u k d (T u (branch u i.idx) k) =
      F u k d (p3ckUnitFlow u (branch u i.idx) k) := by
    rw [hTail,starDifference,hz]
    apply omegaHaarCompletion_pair_ext u
    intro X
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
  exact hRecover.symm.trans ht


theorem starBranchFlow (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hsub : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ k)) →
      InL c (omegaSelectedChildIndices (TreeN.succ d))) :
    F u k d (branchFlow u k a) = mixedGap u k d a := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [← StarCompression.star_pair]
  unfold branchFlow mixedGap
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
  apply sumRL_congr
  intro i _
  rw [StarCompression.star_pair,starBranch u k d i hsub]

theorem actualProjectionPlane (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hkd : TreeN.PathLE k d)
    (hsub : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ k)) →
      InL c (omegaSelectedChildIndices (TreeN.succ d)))
    (ha : FinSum.sumC (r248Arity k) a = 𝟘) :
    let h := branchFlow u k a
    let g := mixedGap u k d a
    P u (r249Base u k) h = h ∧
    P u (r249Base u k) g = S u (TreeR.ofQ (adjacentWeight k d)) h ∧
    F u k d h = g ∧ F u k d g = g := by
  dsimp only
  refine ⟨parentFixesBalancedBranchFlow u k a ha,parentProjectsAdjacentGap u k d a hkd ha,
    starBranchFlow u k d a hsub,?_⟩
  rw [← starBranchFlow u k d a hsub,StarCompression.star_idem]


open PolyId
local notation "px" => PE.var TreeN.zero
local notation "py" => PE.var (TreeN.succ TreeN.zero)
local notation "pc" => PE.var (TreeN.succ (TreeN.succ TreeN.zero))
local notation "pTwo" => PE.one + PE.one

private theorem turnHCertificate : polyCheck
    (pTwo * (pTwo * (pc * px) + -px) + -(pTwo * py + -px))
    (((pTwo * pTwo) * pc + -PE.one) * px + -(pTwo * py)) = true := by
  decide +kernel

private theorem turnGCertificate : polyCheck
    (pTwo * (pTwo * (pc * px) + -(pc * px)) + -(pTwo * py + -py))
    ((pTwo * pc) * px + -py) = true := by
  decide +kernel

theorem actualTurnsOnPlane (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hkd : TreeN.PathLE k d)
    (hsub : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ k)) →
      InL c (omegaSelectedChildIndices (TreeN.succ d)))
    (ha : FinSum.sumC (r248Arity k) a = 𝟘) :
    let h := branchFlow u k a
    let g := mixedGap u k d a
    let s := TreeR.ofQ (adjacentWeight k d)
    StarCompression.turn u k d h =
      D u (S u ((omegaRealTwo * omegaRealTwo) * s + -𝟙) h) (S u omegaRealTwo g) ∧
    StarCompression.turn u k d g = D u (S u (omegaRealTwo * s) h) g := by
  let h := branchFlow u k a
  let g := mixedGap u k d a
  let s := TreeR.ofQ (adjacentWeight k d)
  change StarCompression.turn u k d h =
    D u (S u ((omegaRealTwo * omegaRealTwo) * s + -𝟙) h) (S u omegaRealTwo g) ∧
    StarCompression.turn u k d g = D u (S u (omegaRealTwo * s) h) g
  obtain ⟨hP,gP,hF,gF⟩ := actualProjectionPlane u k d a hkd hsub ha
  constructor
  · apply omegaHaarCompletion_pair_ext u
    intro X
    unfold StarCompression.turn
    rw [hF,omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_scale,gP,hP]
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    exact polyCheck_sound (ρ := lookup [E u X h,E u X g,s]) turnHCertificate
  · apply omegaHaarCompletion_pair_ext u
    intro X
    unfold StarCompression.turn
    rw [gF,omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_scale,gP]
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    exact polyCheck_sound (ρ := lookup [E u X h,E u X g,s]) turnGCertificate


theorem actualTurnsOnUniformPart (u : N) (k d : TreeN)
    (hkd : TreeN.PathLE k d)
    (hsub : ∀ c, InL c (omegaSelectedChildIndices (TreeN.succ k)) →
      InL c (omegaSelectedChildIndices (TreeN.succ d))) :
    let h := branchFlow u k (fun _ => 𝟙)
    let g := mixedGap u k d (fun _ => 𝟙)
    StarCompression.turn u k d h = D u h (S u omegaRealTwo g) ∧
    StarCompression.turn u k d g = D u (Z u) g := by
  let h := branchFlow u k (fun _ => 𝟙)
  let g := mixedGap u k d (fun _ => 𝟙)
  change StarCompression.turn u k d h = D u h (S u omegaRealTwo g) ∧
    StarCompression.turn u k d g = D u (Z u) g
  have hF : F u k d h = g := starBranchFlow u k d _ hsub
  have gF : F u k d g = g := by rw [← hF,StarCompression.star_idem]
  have hP : P u (r249Base u k) h = Z u := parentProjectsUniformFlowZero u k
  have gP : P u (r249Base u k) g = Z u := parentProjectsUniformGapZero u k d hkd
  constructor
  · apply omegaHaarCompletion_pair_ext u
    intro X
    unfold StarCompression.turn
    rw [hF,omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_scale,gP,hP,omegaHaarCompletion_scale_zeroVector,
      (omegaHaarCompletion_difference_zero_iff u _ _).mpr rfl]
    simp only [omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
    rw [neg_add,neg_neg,add_comm]
  · apply omegaHaarCompletion_pair_ext u
    intro X
    unfold StarCompression.turn
    rw [gF,omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_scale,gP,omegaHaarCompletion_scale_zeroVector,
      (omegaHaarCompletion_difference_zero_iff u _ _).mpr rfl]
    simp only [omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]

local notation "nx" => TreeN.succ
private def seven : TreeN := nx (nx (nx (nx (nx (nx TreeN.one)))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem adjacentQuarter : (omegaRealTwo * omegaRealTwo) * TreeR.ofQ (adjacentWeight TreeN.one seven) = 𝟙 := by
  change (((𝟙 : TreeR QStar) + 𝟙) * (𝟙 + 𝟙)) * TreeR.ofQ (adjacentWeight TreeN.one seven) = 𝟙
  simp only [← TreeR.ofQ_one,← TreeR.ofQ_add,← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  exact @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl
end LocalStar.Rootless.AdjacentOrbitPlane
