import Phase3_0220.CL218NativeStarCancellation
import Phase3_0220.CL218CrossingSpan
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeStarReturn.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeStarReturn; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeStarReturn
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
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => StarCompression.star
local notation "T" => StarCompression.turn

theorem rebase_child_star (p : N) (b d m : TreeN) (c : Child (r248Arity b))
    (x : H (omegaStep TreeN.zero p c.idx)) :
    let v := omegaStep TreeN.zero p c.idx
    R v p (E v d m x) = NativeStarCancellation.star p b d m c (R v p x) := by
  let v := omegaStep TreeN.zero p c.idx
  change R v p (StarCompression.family v d m (Child.enum (r248Arity d)) x) = _
  unfold NativeStarCancellation.star
  generalize Child.enum (r248Arity d) = L
  induction L with
  | nil => exact r252_rebase_zero v p
  | cons i L ih =>
    rw [StarCompression.family_cons, omegaHaarCompletion_rebase_add,
      omegaHaarCompletion_reminimize_rebase, ih]
    change _ = omegaHaarCompletion_add p
      (S p 𝟙 (P p (CrossCoupling.cut p b d m c i) (R v p x))) _
    rw [omegaHaarCompletion_scale_one]
    rfl

theorem hidden_rebased_zero (p : N) (b d : TreeN) (c : Child (r248Arity b)) :
    let v := omegaStep TreeN.zero p c.idx
    let h := D p (r249Eta p b [c]) (p3bPathProjection p b d [c])
    P v (r249Base v d) (R p v h) = Z v := by
  dsimp only
  rw [← omegaHaarCompletion_reminimize_rebase]
  unfold p3bPathProjection
  rw [omegaHaarCompletion_reminimize_difference]
  change R p _ (D p (P p (r249Deep p b d [c]) (r249Eta p b [c]))
    (P p (r249Deep p b d [c]) (P p (r249Deep p b d [c]) (r249Eta p b [c])))) = _
  rw [omegaHaarCompletion_reminimize_idem, (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    r252_rebase_zero]

theorem hidden_child_star_read_zero (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let v := omegaStep TreeN.zero p c.idx
    let h := D p (r249Eta p b [c]) (p3bPathProjection p b d [c])
    P v (r249Base v d) (E v d m (R p v h)) = Z v := by
  let v := omegaStep TreeN.zero p c.idx
  let h := D p (r249Eta p b [c]) (p3bPathProjection p b d [c])
  let y := P v (r249Base v d) (E v d m (R p v h))
  change y = Z v
  obtain ⟨f,hf⟩ := StarCompression.crossing_span v d m hm (R p v h)
    (hidden_rebased_zero p b d c)
  have hc (j : Child (r248Arity d)) : B v y (ffMCSibV v d j) = 𝟘 := by
    unfold y
    rw [omegaHaarCompletion_reminimize_selfAdjoint, r249_eval_fixed, StarCompression.star_pair]
    rw [← r252_rebase_pair v p, omegaHaarCompletion_rebase_comp, omegaHaarCompletion_rebase_id,
      rebase_child_star p b d m c]
    exact NativeStarCancellation.hidden_star_orthogonal p b d m hd (TreeN.le_of_lt hm) c j
  apply (omegaHaarCompletion_pair_definite v y).mp
  change B v y y = 𝟘
  refine (congrArg (B v y) hf).trans ?_
  unfold StarCompression.visible
  rw [p3b_finite_linear_sum_pair]
  have hz : (fun i : Child (r248Arity d) => f i * B v y (ffMCSibV v d i)) =
      (fun _ => (𝟘 : F)) := funext (fun i => (congrArg (fun z => f i*z) (hc i)).trans (mul_zero _))
  rw [hz]
  induction Child.enum (r248Arity d) with
  | nil => rfl
  | cons i xs ih => exact (zero_add _).trans ih

theorem turn_dark_formula (p : N) (d m : TreeN) (x : H p)
    (h₁ : P p (r249Base p d) x = Z p)
    (h₂ : P p (r249Base p d) (E p d m x) = Z p) :
    T p d m x = D p x (S p omegaRealTwo (E p d m x)) := by
  unfold StarCompression.turn
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_reflection_right,
    omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale, h₁, h₂,
    omegaHaarCompletion_scale_zeroVector,
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    omegaHaarCompletion_pair_zero_right, mul_zero, zero_add,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right, neg_add, neg_neg, add_comm]

theorem star_difference (p : N) (d m : TreeN) (x y : H p) :
    E p d m (D p x y) = D p (E p d m x) (E p d m y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [← StarCompression.star_pair, omegaHaarCompletion_pair_difference_right,
    StarCompression.star_pair, StarCompression.star_pair, omegaHaarCompletion_pair_difference_right]

theorem star_scale (p : N) (d m : TreeN) (s : F) (x : H p) :
    E p d m (S p s x) = S p s (E p d m x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [← StarCompression.star_pair, omegaHaarCompletion_pair_scale_right,
    StarCompression.star_pair, omegaHaarCompletion_pair_scale_right]

theorem turn_square_dark (p : N) (d m : TreeN) (x : H p)
    (h₁ : P p (r249Base p d) x = Z p)
    (h₂ : P p (r249Base p d) (E p d m x) = Z p) :
    T p d m (T p d m x) = x := by
  have ht := turn_dark_formula p d m x h₁ h₂
  have hs : E p d m (T p d m x) = D p (E p d m x) (S p omegaRealTwo (E p d m x)) := by
    rw [ht, star_difference, star_scale, StarCompression.star_idem]
  have hy : P p (r249Base p d) (D p (E p d m x) (S p omegaRealTwo (E p d m x))) = Z p := by
    rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale, h₂,
      omegaHaarCompletion_scale_zeroVector, (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl]
  have hh : P p (r249Base p d) (T p d m x) = Z p := by
    rw [ht, omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale, h₁,h₂,
      omegaHaarCompletion_scale_zeroVector, (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl]
  rw [turn_dark_formula p d m (T p d m x) hh (by rw [hs,hy]), hs, ht]
  apply omegaHaarCompletion_pair_ext p
  intro z
  repeat first | rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_scale_right]
  let u := B p z (E p d m x)
  let v := B p z x
  change (v + -(omegaRealTwo*u)) + -(omegaRealTwo*(u + -(omegaRealTwo*u))) = v
  have hu : u + -(omegaRealTwo*u) = -u := by
    rw [omegaRealTwo_mul_eq_add, neg_add, ← add_assoc, add_neg_cancel, zero_add]
  rw [hu, mul_neg,neg_neg,add_assoc,neg_add_cancel,add_zero]

theorem middle_square_fixes_incoming_hidden (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let v := omegaStep TreeN.zero p c.idx
    let h := R p v (D p (r249Eta p b [c]) (p3bPathProjection p b d [c]))
    T v d m (T v d m h) = h := by
  dsimp only
  exact turn_square_dark _ _ _ _ (hidden_rebased_zero p b d c)
    (hidden_child_star_read_zero p b d m hd hm c)

theorem visible_remainder_star_fixed (p : N) (d m : TreeN) (hm : TreeN.PathLT d m)
    (x : H p) (h₁ : P p (r249Base p d) x = x)
    (h₂ : ∀ i : Child (r248Arity d), B p x (ffMCSibV p d i) = 𝟘) :
    P p (r249Base p d) (E p d m x) = E p d m x := by
  let a := r249Base p d
  apply omegaHaarCompletion_pair_ext p
  intro z
  have hz : P p a (D p z (P p a z)) = Z p := by
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  obtain ⟨f,hf⟩ := StarCompression.crossing_span p d m hm _ hz
  have ht := congrArg (B p x) hf
  unfold StarCompression.visible at ht
  rw [p3b_finite_linear_sum_pair] at ht
  have hzero : (fun i : Child (r248Arity d) => f i*B p x (ffMCSibV p d i)) =
      (fun _ => (𝟘 : F)) := funext (fun i => (congrArg (fun z => f i*z) (h₂ i)).trans (mul_zero _))
  rw [hzero] at ht
  have hs : sumRL (Child.enum (r248Arity d)) (fun _ => (𝟘 : F)) = 𝟘 := by
    induction Child.enum (r248Arity d) with
    | nil => rfl
    | cons i xs ih => exact (zero_add _).trans ih
  rw [hs, ← omegaHaarCompletion_reminimize_selfAdjoint, h₁, ← StarCompression.star_pair,
    omegaHaarCompletion_pair_difference_right, ← omegaHaarCompletion_reminimize_selfAdjoint] at ht
  rw [omegaHaarCompletion_pair_comm p z _, omegaHaarCompletion_pair_comm p z (E p d m x)]
  exact (eq_of_add_neg_eq_zero ht).symm

theorem turn_light_formula (p : N) (d m : TreeN) (x : H p)
    (h₁ : P p (r249Base p d) x = x)
    (h₂ : P p (r249Base p d) (E p d m x) = E p d m x) :
    T p d m x = D p (S p omegaRealTwo (E p d m x)) x := by
  unfold StarCompression.turn
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_reflection_right, omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_scale, h₁, h₂, omegaRealTwo_mul_eq_add,
    add_assoc, add_neg_cancel, add_zero]

theorem turn_square_light (p : N) (d m : TreeN) (x : H p)
    (h₁ : P p (r249Base p d) x = x)
    (h₂ : P p (r249Base p d) (E p d m x) = E p d m x) :
    T p d m (T p d m x) = x := by
  have ht := turn_light_formula p d m x h₁ h₂
  have hs : E p d m (T p d m x) = E p d m x := by
    rw [ht,star_difference,star_scale,StarCompression.star_idem]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      omegaRealTwo_mul_eq_add, add_assoc,add_neg_cancel,add_zero]
  have hh : P p (r249Base p d) (T p d m x) = T p d m x := by
    rw [ht,omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,h₁,h₂]
  rw [turn_light_formula p d m (T p d m x) hh (by rw [hs,h₂]),hs,ht]
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,neg_add,neg_neg,
    ← add_assoc,add_neg_cancel,zero_add]

end LocalStar.Rootless.NativeStarReturn
