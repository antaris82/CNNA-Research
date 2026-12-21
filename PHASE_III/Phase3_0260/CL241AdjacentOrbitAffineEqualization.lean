import Phase3_0260.CL241AdjacentOrbitEqualization
import Phase3_0260.CL241AdjacentOrbitReturns

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.AdjacentOrbitAffineEqualization
open Energy AdjacentBalancedSpan AdjacentOrbitPlane AdjacentOrbitRow AdjacentOrbitCoordinates AdjacentOrbitEqualization

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "C" => r164EdgeCoord
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "W" => StarCompression.turn

theorem uniformTurnRow (u : N) (k d : TreeN)
    (hkd : TreeN.PathLE k d)
    (hi : ∀ i, ListOps.InL i (omegaSelectedChildIndices (TreeN.succ k)) →
      ListOps.InL i (omegaSelectedChildIndices (TreeN.succ d)))
    (i : J k) :
    C u (W u k d (branchFlow u k (fun _ => 𝟙))) (u,i.idx) = 𝟙 := by
  rw [(actualTurnsOnUniformPart u k d hkd hi).1]
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change C u (branchFlow u k (fun _ => 𝟙)) (u,i.idx) +
    -(omegaRealTwo * C u (mixedGap u k d (fun _ => 𝟙)) (u,i.idx)) = 𝟙
  rw [branchFlowRow,mixedGapFirstRowZero,TreeR.ofQ_one,mul_zero,neg_zero,add_zero]

theorem affineActualTurnRowEqualizesIff (u : N) (k d : TreeN) (a : (J k) → QStar)
    (hkd : TreeN.PathLE k d)
    (hi : ∀ i, ListOps.InL i (omegaSelectedChildIndices (TreeN.succ k)) →
      ListOps.InL i (omegaSelectedChildIndices (TreeN.succ d)))
    (ha : FinSum.sumC (r248Arity k) a = 𝟘) (i j : J k) (hne : a i ≠ a j)
    (α β zrow : TreeR QStar) (hnα : α ≠ 𝟘) (z : H u)
    (hz : ∀ i : J k, C u (W u k d z) (u,i.idx) = zrow) :
    let x := A u z (A u (S u β (branchFlow u k (fun _ => 𝟙))) (S u α (branchFlow u k a)))
    (∀ i j : J k, C u (W u k d x) (u,i.idx) = C u (W u k d x) (u,j.idx)) ↔
      AdmittedStarClassification.admittedPairs k d := by
  dsimp only
  have he (i : J k) :
      C u (W u k d (A u z (A u (S u β (branchFlow u k (fun _ => 𝟙))) (S u α (branchFlow u k a))))) (u,i.idx) =
        zrow + (β + α * C u (W u k d (branchFlow u k a)) (u,i.idx)) := by
    simp only [NativeCompoundFrame.turn_add,NativeCompoundFrame.turn_scale]
    unfold r164EdgeCoord
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left]
    change C u (W u k d z) (u,i.idx) +
      (β * C u (W u k d (branchFlow u k (fun _ => 𝟙))) (u,i.idx) +
        α * C u (W u k d (branchFlow u k a)) (u,i.idx)) = _
    rw [hz i,uniformTurnRow u k d hkd hi i,mul_one]
    rfl
  rw [← balancedTurnRowEqualizesIff u k d a hkd hi ha i j hne]
  constructor
  · intro h p q
    have hh := h p q
    rw [he p,he q] at hh
    exact TreeR.mul_left_cancel_of_ne hnα (add_left_cancel (add_left_cancel hh))
  · intro h p q
    rw [he p,he q,h p q]

end LocalStar.Rootless.AdjacentOrbitAffineEqualization
