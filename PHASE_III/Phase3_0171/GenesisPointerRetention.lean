import Phase3_0105.Memory
import Phase3_0113.FixedArityWords
import LocalStar.PolyIdentity

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "I" => cnnaMemory_iter
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar

theorem ff_pointer_lag_pair (o : N) (U : H o → H o)
    (hu : ∀ a b, B o (U a) (U b) = B o a b) (x y : H o) (i d : TreeN) :
    B o (I o U i x) (I o U (i + d) y) = B o x (I o U d y) := by
  induction i with
  | nil => rfl
  | cons c i ih =>
    cases c
    change B o (U (I o U i x)) (U (I o U (i + d) y)) = _
    rw [hu,ih]

theorem ff_pointer_lag_residual (o : N) (a : OmegaHaarAnchorIndex) (U : H o → H o)
    (hu : ∀ x y, B o (U x) (U y) = B o x y) (x y : H o)
    (hx : P o a x = Z o) (i d : TreeN) :
    B o (I o U i x) (I o U (i + d) y) = B o x (Q o a (I o U d y)) := by
  rw [ff_pointer_lag_pair o U hu]
  change B o x (I o U d y) = B o x (D o (I o U d y) (P o a (I o U d y)))
  rw [omegaHaarCompletion_pair_difference_right,
    ← omegaHaarCompletion_reminimize_selfAdjoint, hx,
    omegaHaarCompletion_pair_zero_left,neg_zero,add_zero]

private def v0 : PE := PE.var TreeN.zero
private def v1 : PE := PE.var TreeN.one

private theorem ffPointerSquareCert : polyCheck
    ((v0 + -(v1*v1)) + -(v1*(v1 + -v1))) (v0 + -(v1*v1)) = true := by
  decide +kernel

private theorem ffPointerUnitPairSquare (o : N) (x y : H o) (hx : B o x x = 𝟙) :
    B o x y * B o x y ≤ B o y y := by
  let b := B o x y
  let v := D o y (S o b x)
  have he : B o v v = B o y y + -(b*b) := by
    unfold v
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_comm o y x,hx,mul_one]
    exact polyCheck_sound (ρ := lookup [B o y y,b]) ffPointerSquareCert
  have hn := omegaHaarCompletion_pair_nonneg o v
  rw [he] at hn
  have hr := TreeR.add_le_add_right (b*b) hn
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hr
  exact hr

theorem ff_pointer_lag_leakage (o : N) (a : OmegaHaarAnchorIndex) (U : H o → H o)
    (hu : ∀ x y, B o (U x) (U y) = B o x y) (x y : H o)
    (hn : B o x x = 𝟙) (hx : P o a x = Z o) (i d : TreeN) :
    let b := B o (I o U i x) (I o U (i + d) y)
    b*b ≤ E o (Q o a (I o U d y)) := by
  dsimp only
  rw [ff_pointer_lag_residual o a U hu x y hx,← omegaHaarCompletion_pair_self]
  exact ffPointerUnitPairSquare o x _ hn

theorem ff_pointer_word_lag_leakage (o : N) (a : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (x y : H o)
    (hn : B o x x = 𝟙) (hx : P o a x = Z o) (i d : TreeN) :
    let U := r181ResponseEval o (p3dkPrimitiveWordExpr w)
    let b := B o (I o U i x) (I o U (i + d) y)
    b*b ≤ E o (Q o a (I o U d y)) :=
  ff_pointer_lag_leakage o a _ (p3dk_primitive_word_pair o w) x y hn hx i d

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_pointer_lag_pair
#print axioms LocalStar.Rootless.ff_pointer_lag_residual
#print axioms LocalStar.Rootless.ff_pointer_lag_leakage
#print axioms LocalStar.Rootless.ff_pointer_word_lag_leakage
