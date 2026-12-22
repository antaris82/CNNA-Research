import Phase3_0260.CL241AdjacentOrbitRow
import Phase3_0260.CL241AdjacentGainClassification

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.AdjacentOrbitEqualization
open Energy AdjacentBalancedSpan AdjacentOrbitPlane AdjacentOrbitRow AdjacentOrbitCoordinates AdjacentGainClassification

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "C" => r164EdgeCoord
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "W" => StarCompression.turn

def quarterCoefficient (k d : TreeN) : QStar :=
  let α := adjacentWeight k d
  α + α + (α + α) + -𝟙

theorem balancedTurnRow (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hkd : TreeN.PathLE k d)
    (hi : ∀ i, ListOps.InL i (omegaSelectedChildIndices (TreeN.succ k)) →
      ListOps.InL i (omegaSelectedChildIndices (TreeN.succ d)))
    (ha : FinSum.sumC (r248Arity k) a = 𝟘) (i : J k) :
    C u (W u k d (branchFlow u k a)) (u,i.idx) = TreeR.ofQ (quarterCoefficient k d * a i) := by
  rw [(actualTurnsOnPlane u k d a hkd hi ha).1]
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left]
  change ((omegaRealTwo * omegaRealTwo) * TreeR.ofQ (adjacentWeight k d) + -𝟙) *
    C u (branchFlow u k a) (u,i.idx) + -(omegaRealTwo * C u (mixedGap u k d a) (u,i.idx)) = _
  rw [branchFlowRow,mixedGapFirstRowZero,mul_zero,neg_zero,add_zero]
  have htwo : omegaRealTwo = TreeR.ofQ ((𝟙 + 𝟙) : QStar) := by
    rw [TreeR.ofQ_add,TreeR.ofQ_one]
    rfl
  rw [htwo,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_one (K := QStar),
    ← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  unfold quarterCoefficient
  simp only [right_distrib,one_mul]

theorem balancedTurnRowEqualizesIff (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hkd : TreeN.PathLE k d)
    (hi : ∀ i, ListOps.InL i (omegaSelectedChildIndices (TreeN.succ k)) →
      ListOps.InL i (omegaSelectedChildIndices (TreeN.succ d)))
    (ha : FinSum.sumC (r248Arity k) a = 𝟘) (i j : J k)
    (hne : a i ≠ a j) :
    (∀ x y : J k, C u (W u k d (branchFlow u k a)) (u,x.idx) =
      C u (W u k d (branchFlow u k a)) (u,y.idx)) ↔ AdmittedStarClassification.admittedPairs k d := by
  have hh : quarterCoefficient k d = 𝟘 ↔ AdmittedStarClassification.admittedPairs k d := by
    rw [← adjacentQuarterExactlyAdmitted k d]
    change StarSampling.four (adjacentWeight k d) + -𝟙 = 𝟘 ↔ _
    exact ⟨eq_of_add_neg_eq_zero,fun h => by rw [h,add_neg_cancel]⟩
  constructor
  · intro h
    have e := h i j
    rw [balancedTurnRow u k d a hkd hi ha i,balancedTurnRow u k d a hkd hi ha j] at e
    cases LocalStar.decEqK (quarterCoefficient k d) 𝟘 with
    | isTrue hz => exact hh.mp hz
    | isFalse hz => exact False.elim (hne (mul_left_cancel' hz (TreeR.ofQ_injective e)))
  · intro h x y
    rw [balancedTurnRow u k d a hkd hi ha x,balancedTurnRow u k d a hkd hi ha y,hh.mpr h,zero_mul,zero_mul]

end LocalStar.Rootless.AdjacentOrbitEqualization
