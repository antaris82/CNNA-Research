import Phase3_0260.CL241AdjacentOrbitGenericWeights

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentOrbitGenericSplit
open Energy SComplex AdjacentBalancedSpan AdjacentOrbitReturns AdjacentOrbitGenericWeights RootBlockFlowSpan

local notation "o" => TreeN.zero
local notation "nx" => TreeN.succ
local notation "N" => OmegaNode o
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "C" => r164EdgeCoord
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "T" => p3ckFlowTail
local notation "U" => p3ckUnitFlow
local notation "W" => StarCompression.turn
local notation "branch" => omegaStep o

def gapVector (u : N) (b k : TreeN) (j : J k) : H u :=
  D u (T u (branch u j.idx) b) (T u (branch u j.idx) k)

def narrowGapSum (u : N) (b k : TreeN) : H u :=
  p3bFiniteLinearSum u (Child.enum (r248Arity k)) (gapVector u b k)
    (fun j => TreeR.ofQ (selectedWeight b j.idx))

private theorem flowDifference (u : N) (b k j : TreeN) :
    U u (branch u j) b = A u (D u (T u (branch u j) b) (T u (branch u j) k)) (U u (branch u j) k) := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
  unfold p3ckFlowTail
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  rw [LocalStar.neg_sub_eq,add_assoc,add_assoc,LocalStar.sub_add_cancel',neg_add_cancel,add_zero]

theorem genericRadialTailSplit (u : N) (b k : TreeN) (hk : TreeN.PathLE b k) :
    T u u b = S u (TreeR.ofQ (inv (r249P b)))
      (A u (narrowGapSum u b k)
        (A u (S u (TreeR.ofQ (meanWeight b k)) (branchFlow u k (fun _ => 𝟙)))
          (branchFlow u k (generalContrast b k)))) := by
  rw [radialTailSplitsAtChildren]
  apply omegaHaarCompletion_pair_ext u
  intro X
  unfold narrowGapSum branchFlow
  rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,
    p3b_finite_linear_sum_pair,← sumRL_mul_left]
  change sumRL (Child.enum (r248Arity b))
    (fun j => TreeR.ofQ (inv (r249P b)) * E u X (U u (branch u j.idx) b)) = _
  rw [extendSelectedSum b k hk (fun j => TreeR.ofQ (inv (r249P b)) * E u X (U u (branch u j) b))]
  simp only [← sumRL_add,← sumRL_mul_left]
  apply sumRL_congr
  intro j _
  rw [mul_left_comm (TreeR.ofQ (selectedWeight b j.idx)),flowDifference u b k j.idx,
    omegaHaarCompletion_pair_add_right,TreeR.ofQ_one,one_mul]
  change TreeR.ofQ (inv (r249P b)) *
    (TreeR.ofQ (selectedWeight b j.idx) *
      (E u X (gapVector u b k j) + E u X (U u (branch u j.idx) k))) = _
  rw [left_distrib (TreeR.ofQ (selectedWeight b j.idx)),← right_distrib,← TreeR.ofQ_add]
  unfold generalContrast
  rw [add_left_comm,add_neg_cancel,add_zero]

private theorem turnFiniteSum (u : N) (k d : TreeN) (L : List α) (f : α → H u) (a : α → TreeR QStar) :
    W u k d (p3bFiniteLinearSum u L f a) = p3bFiniteLinearSum u L (fun j => W u k d (f j)) a := by
  induction L with
  | nil =>
    change W u k d (omegaHaarCompletion_zero u) = omegaHaarCompletion_zero u
    have h := NativeCompoundFrame.turn_scale u k d (𝟘 : TreeR QStar) (omegaHaarCompletion_zero u)
    rwa [omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_zero] at h
  | cons j L ih =>
    change W u k d (A u (S u (a j) (f j)) (p3bFiniteLinearSum u L f a)) =
      A u (S u (a j) (W u k d (f j))) (p3bFiniteLinearSum u L (fun i => W u k d (f i)) a)
    rw [NativeCompoundFrame.turn_add,NativeCompoundFrame.turn_scale,ih]

theorem narrowGapSumFixed (u : N) (b k d : TreeN)
    (hb : TreeN.PathLE b k) (hd : TreeN.PathLE k d) :
    W u k d (narrowGapSum u b k) = narrowGapSum u b k := by
  unfold narrowGapSum
  rw [turnFiniteSum]
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
  apply sumRL_congr
  intro j _
  have h : W u k d (gapVector u b k j) = gapVector u b k j :=
    turnFixesNarrowDifference u k b d j (selectedLabelsMonotone b k hb) (selectedLabelsMonotone k d hd)
  rw [h]

theorem narrowGapSumRowZero (u : N) (b k i : TreeN) : C u (narrowGapSum u b k) (u,i) = 𝟘 := by
  unfold narrowGapSum r164EdgeCoord
  rw [omegaHaarCompletion_pair_comm u (p3bFiniteLinearSum u _ _ _),p3b_finite_linear_sum_pair]
  apply sumRL_eq_zero
  intro j _
  rw [omegaHaarCompletion_pair_comm u (r163EdgeUnit u (u,i))]
  unfold gapVector
  rw [omegaHaarCompletion_pair_difference_left]
  change TreeR.ofQ (selectedWeight b j.idx) *
    (C u (T u (branch u j.idx) b) (u,i) + -C u (T u (branch u j.idx) k) (u,i)) = 𝟘
  have hm := omega_not_inCone_child_parent o u j.idx
  rw [p3ck_tail_off_cone u (branch u j.idx) b (u,i) hm,
    p3ck_tail_off_cone u (branch u j.idx) k (u,i) hm,neg_zero,add_zero,mul_zero]

end LocalStar.Rootless.AdjacentOrbitGenericSplit
