import Phase3_0260.CL241RootBlockFlowSpan

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentBalancedSpan
open Energy SComplex RootBlockFlowSpan ParentRootReduction

local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "U" => r163EdgeUnit
local notation "T" => p3ckFlowTail
local notation "branch" => omegaStep TreeN.zero

def branchFlow (u : N) (k : TreeN) (a : (J k) → QStar) : H u :=
  p3bFiniteLinearSum u (Child.enum (r248Arity k))
    (fun i => p3ckUnitFlow u (branch u i.idx) k) (fun i => TreeR.ofQ (a i))

private theorem rootDropNonzero (k : TreeN) :
    omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙 ≠ 𝟘 := by
  unfold omegaSectorLevelDrop
  rw [omegaNoteSectorProfile_zero,zero_add]
  change -(𝟙 * (𝟙 + -(inv (omegaNoteArity (TreeN.succ k)) * 𝟙))) ≠ 𝟘
  rw [one_mul,mul_one]
  intro h
  apply omegaNoteArity_branching_den_ne_zero k
  rw [← neg_neg ((𝟙 : QStar) + -inv (omegaNoteArity (TreeN.succ k))),h,neg_zero]

theorem parentFixesBalancedBranchFlow (u : N) (k : TreeN) (a : (J k) → QStar)
    (ha : FinSum.sumC (r248Arity k) a = 𝟘) :
    P u (r249Base u k) (branchFlow u k a) = branchFlow u k a := by
  let z := omegaSectorLevelDrop (TreeN.succ k) TreeN.zero 𝟙
  let a' := fun i : J k => inv z * a i
  let A := omegaFiniteSectorAmplitudeExtend k a'
  have hA : ∀ i : J k, A i.idx = a' i :=
    fun i => congrFun (omegaFiniteSectorAmplitudeTable_extend k a') i
  have hbal : FinSum.sumC (r248Arity k) (fun i => A i.idx) = 𝟘 := by
    rw [FinSum.sumC_congr hA]
    change FinSum.sumC (r248Arity k) (fun i => inv z * a i) = 𝟘
    rw [FinSum.sumC_mul_left,ha,mul_zero]
  have h : r249Block u k [] A = branchFlow u k a := by
    rw [rootBlockFlowSpan u k A hbal]
    unfold branchFlow
    apply congrArg (p3bFiniteLinearSum u (Child.enum (r248Arity k))
      (fun i => p3ckUnitFlow u (branch u i.idx) k))
    funext i
    rw [show omegaFiniteSectorAmplitudeExtend k (fun j : J k => A j.idx) i.idx = A i.idx from
      congrFun (omegaFiniteSectorAmplitudeTable_extend k (fun j => A j.idx)) i,hA]
    change TreeR.ofQ ((inv z * a i) * z) = _
    rw [mul_comm (inv z) (a i),mul_assoc,LocalStar.inv_mul_self (rootDropNonzero k),mul_one]
  rw [← h]
  exact r228_block_fixed u (r249Base u k) [] A


def radialCoefficient (d : TreeN) : TreeR QStar :=
  TreeR.ofQ (inv (omegaNoteArity (TreeN.succ d) + -𝟙))

private theorem parentPairBranchFlow (u : N) (k : TreeN) (i : J k) (X : H u) :
    E u (P u (r249Base u k) X) (p3ckUnitFlow u (branch u i.idx) k) =
      (𝟙 + radialCoefficient k) * E u (P u (r249Base u k) X) (U u (u,i.idx)) := by
  let F := P u (r249Base u k) X
  let b := E u F (U u (u,i.idx))
  let w := E u F (p3ckUnitFlow u (branch u i.idx) k)
  have h := parentPairWideTail u k k i (TreeN.le_refl _) X
  unfold p3ckFlowTail at h
  rw [omegaParent_step,omegaIncoming_step,omegaHaarCompletion_pair_difference_right] at h
  change w + -b = radialCoefficient k * b at h
  change w = (𝟙 + radialCoefficient k) * b
  calc
    w = (w + -b) + b := (LocalStar.sub_add_cancel' w b).symm
    _ = (𝟙 + radialCoefficient k) * b := by rw [h,right_distrib,one_mul,add_comm]

private theorem parentPairMixedGap (u : N) (k d : TreeN) (i : J k) (X : H u)
    (hkd : TreeN.PathLE k d) :
    E u (P u (r249Base u k) X) (D u (T u (branch u i.idx) k) (T u (branch u i.idx) d)) =
      (radialCoefficient k + -radialCoefficient d) * E u (P u (r249Base u k) X) (U u (u,i.idx)) := by
  rw [omegaHaarCompletion_pair_difference_right,parentPairWideTail u k k i (TreeN.le_refl _) X,
    parentPairWideTail u k d i hkd X]
  unfold radialCoefficient
  rw [right_distrib,neg_mul]

def mixedGap (u : N) (k d : TreeN) (a : (J k) → QStar) : H u :=
  p3bFiniteLinearSum u (Child.enum (r248Arity k))
    (fun i => D u (T u (branch u i.idx) k) (T u (branch u i.idx) d)) (fun i => TreeR.ofQ (a i))

theorem parentProjectsBalancedGap (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hkd : TreeN.PathLE k d) (ha : FinSum.sumC (r248Arity k) a = 𝟘)
    (s : TreeR QStar) (hs : s * (𝟙 + radialCoefficient k) = radialCoefficient k + -radialCoefficient d) :
    P u (r249Base u k) (mixedGap u k d a) = S u s (branchFlow u k a) := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_scale_right,
    ← parentFixesBalancedBranchFlow u k a ha,← omegaHaarCompletion_reminimize_selfAdjoint]
  unfold mixedGap branchFlow
  rw [p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,← sumRL_mul_left]
  apply sumRL_congr
  intro i _
  rw [parentPairMixedGap u k d i X hkd,parentPairBranchFlow,
    mul_left_comm s (TreeR.ofQ (a i)),← mul_assoc s,hs]


private theorem arityGapNonzero (k : TreeN) :
    omegaNoteArity (TreeN.succ k) + -𝟙 ≠ 𝟘 := by
  intro h
  exact TField.natCast_succ_ne_zero (K := QStar) k (by
    change (𝟙 + natCast (TreeN.succ k)) + -𝟙 = 𝟘 at h
    rw [add_comm (𝟙 : QStar) (natCast (TreeN.succ k)),add_assoc,add_neg_cancel,add_zero] at h
    exact h)

def adjacentWeight (k d : TreeN) : QStar :=
  let q := omegaNoteArity (TreeN.succ k)
  let m := omegaNoteArity (TreeN.succ d)
  (inv (q + -𝟙) + -inv (m + -𝟙)) * ((q + -𝟙) * inv q)

theorem adjacentWeightRatio (k d : TreeN) :
    TreeR.ofQ (adjacentWeight k d) * (𝟙 + radialCoefficient k) = radialCoefficient k + -radialCoefficient d := by
  let q := omegaNoteArity (TreeN.succ k)
  let x := q + -𝟙
  have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero _
  have hx : x ≠ 𝟘 := arityGapNonzero k
  have h : (x * inv q) * (𝟙 + inv x) = 𝟙 := by
    rw [mul_comm x (inv q),mul_assoc, left_distrib,mul_one,LocalStar.mul_inv_self hx]
    change inv q * ((q + -𝟙) + 𝟙) = 𝟙
    rw [LocalStar.sub_add_cancel',LocalStar.inv_mul_self hq]
  unfold radialCoefficient adjacentWeight
  rw [← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_one,← TreeR.ofQ_add,← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  rw [mul_assoc]
  change _ * ((x * inv q) * (𝟙 + inv x)) = _
  rw [h,mul_one]

theorem parentProjectsAdjacentGap (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hkd : TreeN.PathLE k d) (ha : FinSum.sumC (r248Arity k) a = 𝟘) :
    P u (r249Base u k) (mixedGap u k d a) =
      S u (TreeR.ofQ (adjacentWeight k d)) (branchFlow u k a) :=
  parentProjectsBalancedGap u k d a hkd ha _ (adjacentWeightRatio k d)


private theorem uniformRowPairZero (u : N) (k : TreeN) (X : H u) :
    sumRL (Child.enum (r248Arity k))
      (fun i => E u (P u (r249Base u k) X) (U u (u,i.idx))) = 𝟘 := by
  have h := congrArg (E u X) (projectedUniformRowZero u k)
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,
    p3b_finite_linear_sum_pair] at h
  exact (sumRL_congr _ (fun i _ => (one_mul (E u (P u (r249Base u k) X) (U u (u,i.idx)))).symm)).trans h

theorem parentProjectsUniformFlowZero (u : N) (k : TreeN) :
    P u (r249Base u k) (branchFlow u k (fun _ => 𝟙)) = omegaHaarCompletion_zero u := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  unfold branchFlow
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,p3b_finite_linear_sum_pair]
  calc
    _ = (𝟙 + radialCoefficient k) * sumRL (Child.enum (r248Arity k))
      (fun i => E u (P u (r249Base u k) X) (U u (u,i.idx))) := by
        rw [← sumRL_mul_left]
        apply sumRL_congr
        intro i _
        rw [TreeR.ofQ_one,one_mul,parentPairBranchFlow]
    _ = 𝟘 := by rw [uniformRowPairZero,mul_zero]

theorem parentProjectsUniformGapZero (u : N) (k d : TreeN) (hkd : TreeN.PathLE k d) :
    P u (r249Base u k) (mixedGap u k d (fun _ => 𝟙)) = omegaHaarCompletion_zero u := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  unfold mixedGap
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right,p3b_finite_linear_sum_pair]
  calc
    _ = (radialCoefficient k + -radialCoefficient d) * sumRL (Child.enum (r248Arity k))
      (fun i => E u (P u (r249Base u k) X) (U u (u,i.idx))) := by
        rw [← sumRL_mul_left]
        apply sumRL_congr
        intro i _
        rw [TreeR.ofQ_one,one_mul,parentPairMixedGap u k d i X hkd]
    _ = 𝟘 := by rw [uniformRowPairZero,mul_zero]

end LocalStar.Rootless.AdjacentBalancedSpan
