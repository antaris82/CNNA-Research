import Phase3_0260.CL241AdjacentBalancedSpan

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentNarrowSplit
open Energy SComplex AdjacentBalancedSpan RootBlockFlowSpan

local notation "N" => OmegaNode TreeN.zero
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "U" => r163EdgeUnit
local notation "T" => p3ckFlowTail
local notation "branch" => omegaStep TreeN.zero
local notation "o" => TreeN.zero
local notation "one" => TreeN.one

def bfirst : J o := ⟨o, by decide +kernel⟩
def bsecond : J o := ⟨one, by decide +kernel⟩
def mfirst : J one := ⟨o, by decide +kernel⟩
def msecond : J one := ⟨one, by decide +kernel⟩
def mthird : J one := ⟨TreeN.succ one, by decide +kernel⟩

private theorem binaryEnum : Child.enum (r248Arity o) = [bfirst,bsecond] := rfl
private theorem ternaryEnum : Child.enum (r248Arity one) = [mfirst,msecond,mthird] := rfl

def rate : QStar := inv (𝟙 + (𝟙 + 𝟙)) + inv (𝟙 + (𝟙 + 𝟙))
def contrast (j : J one) : QStar := (if j = mthird then 𝟘 else 𝟙) + -rate

theorem contrastBalanced : FinSum.sumC (r248Arity one) contrast = 𝟘 := by
  unfold contrast
  rw [FinSum.sumC_add,LocalStar.sumC_const]
  have hi : FinSum.sumC (r248Arity one) (fun j => if j = mthird then (𝟘 : QStar) else 𝟙) = 𝟙 + 𝟙 := by
    rw [FinSum.sumC_eq_fold,ternaryEnum]
    change (if mfirst = mthird then (𝟘 : QStar) else 𝟙) +
      ((if msecond = mthird then 𝟘 else 𝟙) + ((if mthird = mthird then 𝟘 else 𝟙) + 𝟘)) = _
    have h0 : mfirst ≠ mthird := by decide +kernel
    have h1 : msecond ≠ mthird := by decide +kernel
    rw [ite_eq_right h0,ite_eq_right h1,ite_eq_left rfl,add_zero,add_zero]
  rw [hi]
  change (𝟙 + 𝟙) + ((𝟙 + (𝟙 + 𝟙)) * -rate) = 𝟘
  have hn : (𝟙 + (𝟙 + 𝟙) : QStar) ≠ 𝟘 :=
    TField.natCast_succ_ne_zero (K := QStar) (TreeN.succ one)
  unfold rate
  rw [mul_neg,left_distrib,LocalStar.mul_inv_self hn,add_neg_cancel]

private theorem flowDifference (u : N) (i : TreeN) :
    p3ckUnitFlow u (branch u i) o =
      A u (D u (T u (branch u i) o) (T u (branch u i) one)) (p3ckUnitFlow u (branch u i) one) := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
  unfold p3ckFlowTail
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  rw [LocalStar.neg_sub_eq,add_assoc,add_assoc,LocalStar.sub_add_cancel',neg_add_cancel,add_zero]

def narrowGap (u : N) : H u :=
  A u (D u (T u (branch u o) o) (T u (branch u o) one))
    (D u (T u (branch u one) o) (T u (branch u one) one))

def middlePair (u : N) : H u :=
  A u (p3ckUnitFlow u (branch u o) one) (p3ckUnitFlow u (branch u one) one)

private theorem middlePairSplit (u : N) :
    middlePair u = A u (S u (TreeR.ofQ rate) (branchFlow u one (fun _ => 𝟙))) (branchFlow u one contrast) := by
  apply omegaHaarCompletion_pair_ext u
  intro X
  unfold middlePair branchFlow
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,
    ← SComplex.sumRL_mul_left,← SComplex.sumRL_add]
  have h (j : J one) :
      TreeR.ofQ rate * (TreeR.ofQ 𝟙 * E u X (p3ckUnitFlow u (branch u j.idx) one)) +
        TreeR.ofQ (contrast j) * E u X (p3ckUnitFlow u (branch u j.idx) one) =
      TreeR.ofQ (if j = mthird then 𝟘 else 𝟙) * E u X (p3ckUnitFlow u (branch u j.idx) one) := by
    rw [TreeR.ofQ_one,one_mul,← right_distrib,← TreeR.ofQ_add]
    unfold contrast
    rw [add_left_comm,add_neg_cancel,add_zero]
  rw [SComplex.sumRL_congr _ (fun j _ => h j),ternaryEnum]
  change _ = TreeR.ofQ (if mfirst = mthird then 𝟘 else 𝟙) * E u X (p3ckUnitFlow u (branch u o) one) +
    (TreeR.ofQ (if msecond = mthird then 𝟘 else 𝟙) * E u X (p3ckUnitFlow u (branch u one) one) +
      (TreeR.ofQ (if mthird = mthird then 𝟘 else 𝟙) * E u X (p3ckUnitFlow u (branch u (TreeN.succ one)) one) + 𝟘))
  have h0 : mfirst ≠ mthird := by decide +kernel
  have h1 : msecond ≠ mthird := by decide +kernel
  rw [ite_eq_right h0,ite_eq_right h1,ite_eq_left rfl,TreeR.ofQ_one,TreeR.ofQ_zero,one_mul,one_mul,zero_mul,add_zero,add_zero]

theorem binaryTailInTernaryPlane (u : N) :
    T u u o = S u (TreeR.ofQ (inv (omegaNoteArity (TreeN.succ o))))
      (A u (narrowGap u)
        (A u (S u (TreeR.ofQ rate) (branchFlow u one (fun _ => 𝟙))) (branchFlow u one contrast))) := by
  rw [radialTailSplitsAtChildren,binaryEnum]
  rw [← middlePairSplit]
  apply omegaHaarCompletion_pair_ext u
  intro X
  rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_scale_right]
  unfold narrowGap middlePair
  simp only [omegaHaarCompletion_pair_add_right]
  change _ * E u X (p3ckUnitFlow u (branch u o) o) +
    (_ * E u X (p3ckUnitFlow u (branch u one) o) + 𝟘) = _
  rw [flowDifference u o,flowDifference u one,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,add_zero,← left_distrib,add_add_add_comm]

end LocalStar.Rootless.AdjacentNarrowSplit
