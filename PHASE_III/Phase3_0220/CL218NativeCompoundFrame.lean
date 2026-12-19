import Phase3_0220.CL218NativeFirstPlane
import Phase3_0220.CL218NativeStarReturn
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeCompoundFrame.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeCompoundFrame; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeCompoundFrame
open SComplex

set_option maxHeartbeats 600000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => StarCompression.star
local notation "T" => StarCompression.turn

theorem rebase_sum (p v : N) {ι : Type} (L : List ι) (V : ι → H p) (f : ι → F) :
    R p v (p3bFiniteLinearSum p L V f) =
    p3bFiniteLinearSum v L (fun i => R p v (V i)) f := by
  induction L with
  | nil => exact r252_rebase_zero p v
  | cons i L ih =>
    change R p v (A p (S p (f i) (V i)) (p3bFiniteLinearSum p L V f)) =
      A v (S v (f i) (R p v (V i))) (p3bFiniteLinearSum v L (fun j => R p v (V j)) f)
    rw [omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale,ih]

theorem old_visible_transport (p : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) :
    let v := omegaStep TreeN.zero p c.idx
    R p v (StarOverlap.visible p b d hd c) =
    S v (ofQ (r249M b * inv (r249P b) * inv (r249P b)))
      (p3bFiniteLinearSum v (Child.enum (r248Arity b))
        (fun i => ffMCSibV v d (StarOverlap.liftChild b d hd i)) (fun _ => 𝟙)) := by
  dsimp only
  unfold StarOverlap.visible StarOverlap.oldSum
  rw [omegaHaarCompletion_rebase_scale,rebase_sum]
  congr 1

theorem visible_mode_fixed_sum (v : N) (d : TreeN) {ι : Type} (L : List ι)
    (j : ι → Child (r248Arity d)) (f : ι → F) :
    P v (r249Base v d) (p3bFiniteLinearSum v L (fun i => ffMCSibV v d (j i)) f) =
      p3bFiniteLinearSum v L (fun i => ffMCSibV v d (j i)) f := by
  apply omegaHaarCompletion_pair_ext v
  intro z
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair]
  apply sumRL_congr
  intro i _
  rw [omegaHaarCompletion_reminimize_selfAdjoint,r249_eval_fixed]

theorem visible_mode_compress_sum (v : N) (d m : TreeN) (hm : TreeN.PathLE d m) {ι : Type}
    (L : List ι) (j : ι → Child (r248Arity d)) (f : ι → F) :
    let y := p3bFiniteLinearSum v L (fun i => ffMCSibV v d (j i)) f
    P v (r249Base v d) (E v d m y) = S v (ofQ (StarCompression.gain d m)) y := by
  dsimp only
  apply omegaHaarCompletion_pair_ext v
  intro z
  rw [← omegaHaarCompletion_reminimize_selfAdjoint,← StarCompression.star_pair,
    omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair,p3b_finite_linear_sum_pair,
    ← sumRL_mul_left]
  apply sumRL_congr
  intro i _
  rw [StarCompression.star_pair,omegaHaarCompletion_reminimize_selfAdjoint,
    StarCompression.full_column v d m hm,omegaHaarCompletion_pair_scale_right,
    ← mul_assoc,mul_comm (f i),mul_assoc]

theorem middle_visible_modal (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLE d m) (c : Child (r248Arity b)) :
    let v := omegaStep TreeN.zero p c.idx
    let y := R p v (StarOverlap.visible p b d hd c)
    P v (r249Base v d) y = y ∧
      P v (r249Base v d) (E v d m y) = S v (ofQ (StarCompression.gain d m)) y := by
  dsimp only
  rw [old_visible_transport p b d hd c]
  constructor
  · rw [omegaHaarCompletion_reminimize_scale,visible_mode_fixed_sum]
  · rw [NativeStarReturn.star_scale,omegaHaarCompletion_reminimize_scale,visible_mode_compress_sum _ _ _ hm,
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm]

theorem middle_residual_fixed (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let v := omegaStep TreeN.zero p c.idx
    let u := R p v (D p (p3bPathProjection p b d [c]) (StarOverlap.visible p b d hd c))
    T v d m (T v d m u) = u := by
  let v := omegaStep TreeN.zero p c.idx
  let u := R p v (D p (p3bPathProjection p b d [c]) (StarOverlap.visible p b d hd c))
  have h₁ : P v (r249Base v d) u = u := by
    unfold u
    rw [omegaHaarCompletion_rebase_difference,omegaHaarCompletion_reminimize_difference,
      (middle_visible_modal p b d m hd (TreeN.le_of_lt hm) c).1]
    rw [← omegaHaarCompletion_reminimize_rebase]
    unfold p3bPathProjection
    exact congrArg (fun z => D v (R p v z) (R p v (StarOverlap.visible p b d hd c)))
      (omegaHaarCompletion_reminimize_idem p (r249Deep p b d [c]) (r249Eta p b [c]))
  have h₂ (j : Child (r248Arity d)) : B v u (ffMCSibV v d j) = 𝟘 := by
    rw [← r252_rebase_pair v p]
    unfold u
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
    exact StarOverlap.residual_orthogonal p b d hd c j
  exact NativeStarReturn.turn_square_light v d m u h₁
    (NativeStarReturn.visible_remainder_star_fixed v d m hm u h₁ h₂)

theorem turn_add (p : N) (d m : TreeN) (x y : H p) :
    T p d m (A p x y) = A p (T p d m x) (T p d m y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_add_right]
  unfold StarCompression.turn
  repeat rw [← omegaHaarCompletion_reflection_selfAdjoint]
  repeat rw [omegaHaarCompletion_pair_difference_right]
  repeat rw [omegaHaarCompletion_pair_scale_right]
  repeat rw [← StarCompression.star_pair]
  repeat rw [omegaHaarCompletion_pair_add_right]
  rw [left_distrib,neg_add,add_add_add_comm]

theorem turn_scale (p : N) (d m : TreeN) (r : F) (x : H p) :
    T p d m (S p r x) = S p r (T p d m x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_scale_right]
  unfold StarCompression.turn
  repeat rw [← omegaHaarCompletion_reflection_selfAdjoint]
  repeat rw [omegaHaarCompletion_pair_difference_right]
  repeat rw [omegaHaarCompletion_pair_scale_right]
  rw [NativeStarReturn.star_scale,omegaHaarCompletion_pair_scale_right,
    left_distrib,mul_neg,mul_left_comm]

theorem turn_mode_actions (p : N) (d m : TreeN) (y : H p) (l : F)
    (h₁ : P p (r249Base p d) y = y) (h₂ : P p (r249Base p d) (E p d m y) = S p l y) :
    T p d m y = A p (S p ((omegaRealTwo*omegaRealTwo)*l + -omegaRealTwo+𝟙) y)
      (S p (-omegaRealTwo) (E p d m y)) ∧
    T p d m (E p d m y) =
      A p (S p (omegaRealTwo*l) y) (S p (𝟙 + -omegaRealTwo) (E p d m y)) := by
  have hex (z : H p) : T p d m z =
      A p (S p (omegaRealTwo*omegaRealTwo) (P p (r249Base p d) (E p d m z)))
        (A p (S p (-omegaRealTwo) (P p (r249Base p d) z)) (A p (S p (-omegaRealTwo) (E p d m z)) z)) := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold StarCompression.turn
    rw [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_scale]
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right] |
      rw [omegaHaarCompletion_pair_difference_right]
    rw [neg_mul,neg_mul,omegaHaarResponseStep_scalar_expand]
  constructor
  · rw [hex,h₁,h₂]
    apply omegaHaarCompletion_pair_ext p
    intro z
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right]
    rw [right_distrib,right_distrib,one_mul,mul_assoc (omegaRealTwo*omegaRealTwo)]
    let u := (omegaRealTwo*omegaRealTwo)*(l*B p z y)
    let v := -omegaRealTwo * B p z y
    let t := -omegaRealTwo * B p z (E p d m y)
    let s := B p z y
    change u+(v+(t+s)) = ((u+v)+s)+t
    rw [add_comm t s, ← add_assoc u, ← add_assoc (u+v)]
  · rw [hex,StarCompression.star_idem,h₂]
    apply omegaHaarCompletion_pair_ext p
    intro z
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right]
    rw [right_distrib,one_mul,mul_assoc omegaRealTwo l]
    have ht (z : F) : (omegaRealTwo*omegaRealTwo)*z + (-omegaRealTwo)*z = omegaRealTwo*z := by
      rw [mul_assoc,neg_mul,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]
    rw [← add_assoc,ht,add_comm (-omegaRealTwo * B p z (E p d m y))]

end LocalStar.Rootless.NativeCompoundFrame
