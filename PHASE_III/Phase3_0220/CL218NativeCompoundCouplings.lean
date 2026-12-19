import Phase3_0220.CL218NativeCompoundClosure
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): accepted candidate file candidates/CL-218/4d64e23acefe43698f096e6daa81f780/NativeCompoundCouplings.lean, body verbatim; integrated as native module Phase3_0220.CL218NativeCompoundCouplings; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeCompoundCouplings
open SComplex NativeFirstPlane NativeCompoundFrame NativeCompoundClosure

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
local notation "W" => omegaHaarCompletion_responseStep

theorem sector_visible_original (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLE d m) (c : Child (r248Arity b)) :
    let a := r249Deep p b d [c]
    let y := StarOverlap.visible p b d hd c
    let l := ofQ (StarCompression.gain d m)
    P p a y = y ∧ P p a (middleProject p b d m c y) = S p l y := by
  let v := omegaStep TreeN.zero p c.idx
  let y := StarOverlap.visible p b d hd c
  let a := r249Deep p b d [c]
  have h := middle_visible_modal p b d m hd hm c
  dsimp only at h
  constructor
  · have hh := congrArg (R v p) h.1
    change R v p (P v a (R p v y)) = R v p (R p v y) at hh
    rw [omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_rebase_comp,
      omegaHaarCompletion_rebase_id] at hh
    exact hh
  · have hh := congrArg (R v p) h.2
    change R v p (P v a (StarCompression.star v d m (R p v y))) = R v p (S v _ (R p v y)) at hh
    rw [omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_rebase_scale,
      omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id] at hh
    exact hh

theorem middle_partner_first_square_fixed (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let a := r249Base p b
    let e := r249Deep p b d [c]
    let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
    let z := middleProject p b d m c y
    let t := D p (S p (ofQ (StarCompression.gain d m)) y) z
    W p a e (W p a e t) = t := by
  let a := r249Base p b
  let e := r249Deep p b d [c]
  let w := r249Eta p b [c]
  let r := p3bPathProjection p b d [c]
  let hd₀ := TreeN.le_of_lt hd
  let hm₀ := TreeN.le_of_lt hm
  let y := StarOverlap.visible p b d hd₀ c
  let z := middleProject p b d m c y
  let t := D p (S p (ofQ (StarCompression.gain d m)) y) z
  let v := omegaStep TreeN.zero p c.idx
  let h := D p w r
  change W p a e (W p a e t) = t
  have hh : P p e h = Z p := by
    unfold h r p3bPathProjection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  have hy : P p e y = y := (sector_visible_original p b d m hd₀ hm₀ c).1
  have ht : P p e t = Z p := by
    unfold t
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hy,
      (sector_visible_original p b d m hd₀ hm₀ c).2]
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
  have hhy : B p h y = 𝟘 := by
    rw [← hy,← omegaHaarCompletion_reminimize_selfAdjoint,hh,omegaHaarCompletion_pair_zero_left]
  have hhz : B p h z = 𝟘 := by
    rw [← r252_rebase_pair p v]
    unfold z middleProject
    dsimp only
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,← StarCompression.star_pair]
    have hV : P v (r249Base v d) (R p v y) = R p v y :=
      (middle_visible_modal p b d m hd₀ hm₀ c).1
    change B v (StarCompression.star v d m (R p v h)) (R p v y) = 𝟘
    rw [← hV, ← omegaHaarCompletion_reminimize_selfAdjoint v (r249Base v d)
      (StarCompression.star v d m (R p v h)) (R p v y)]
    rw [NativeStarReturn.hidden_child_star_read_zero p b d m hd₀ hm c,
      omegaHaarCompletion_pair_zero_left]
  have hht : B p h t = 𝟘 := by
    unfold t
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hhy,hhz,
      mul_zero,neg_zero,add_zero]
  have hrt : B p r t = 𝟘 := by
    unfold r p3bPathProjection
    rw [omegaHaarCompletion_reminimize_selfAdjoint,ht,omegaHaarCompletion_pair_zero_right]
  have hwt : B p w t = 𝟘 := by
    have hw : A p r h = w := diff_add p w r
    rw [← hw,omegaHaarCompletion_pair_add_left,hrt,hht,add_zero]
  apply native_perp_fixed p b d hd c t hwt
  have ha := r249_eta_angleMode p b d hd₀ [c]
  have he := ha.2
  unfold omegaHaarAngle at he
  rw [ha.1] at he
  unfold partner
  rw [he,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change B p r t + -(ofQ (r249Lambda b d (Word.depth [c])) * B p w t) = 𝟘
  rw [hrt,hwt,mul_zero,neg_zero,add_zero]

theorem visible_residual_pair_zero (p : N) (b d : TreeN) (hd : TreeN.PathLE b d)
    (c : Child (r248Arity b)) :
    let q := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d hd c
    B p (D p q y) y = 𝟘 := by
  dsimp only
  let x := D p (p3bPathProjection p b d [c]) (StarOverlap.visible p b d hd c)
  change B p x (StarOverlap.visible p b d hd c) = 𝟘
  have hx (j : Child (r248Arity d)) : B p x (StarOverlap.childMode p b d c j) = 𝟘 :=
    StarOverlap.residual_orthogonal p b d hd c j
  unfold StarOverlap.visible StarOverlap.oldSum
  rw [omegaHaarCompletion_pair_scale_right,p3b_finite_linear_sum_pair]
  have h : (fun i : Child (r248Arity b) =>
      (𝟙 : F) * B p x (StarOverlap.childMode p b d c (StarOverlap.liftChild b d hd i))) =
      fun _ => 𝟘 := funext (fun i => (congrArg (fun z : F => 𝟙*z) (hx _)).trans (mul_zero _))
  rw [h]
  have hz : sumRL (Child.enum (r248Arity b)) (fun _ => (𝟘 : F)) = 𝟘 := by
    induction Child.enum (r248Arity b) with
    | nil => rfl
    | cons i xs ih => exact (zero_add _).trans ih
  rw [hz,mul_zero]

theorem first_square_visible_remainder (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLE d m) (c : Child (r248Arity b)) :
    let a := r249Base p b
    let e := r249Deep p b d [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
    let f := D p y (S p (ofQ (r249M b * inv (r249P b))) r)
    W p a e (W p a e f) = f := by
  let a := r249Base p b
  let e := r249Deep p b d [c]
  let w := r249Eta p b [c]
  let r := p3bPathProjection p b d [c]
  let hd₀ := TreeN.le_of_lt hd
  let y := StarOverlap.visible p b d hd₀ c
  let rho := ofQ (r249M b * inv (r249P b))
  let f := D p y (S p rho r)
  change W p a e (W p a e f) = f
  have hp := visible_residual_pair_zero p b d hd₀ c
  change B p (D p r y) y = 𝟘 at hp
  rw [omegaHaarCompletion_pair_difference_left] at hp
  have hr : B p r f = 𝟘 := by
    unfold f
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
      eq_of_add_neg_eq_zero hp,StarOverlap.visible_fraction p b d hd₀ c,add_neg_cancel]
  have hy : P p e y = y := (sector_visible_original p b d m hd₀ hm c).1
  have hf : P p e f = f := by
    unfold f
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hy]
    unfold r p3bPathProjection
    rw [omegaHaarCompletion_reminimize_idem]
  have hw : B p w f = 𝟘 := by
    calc
      _ = B p w (P p e f) := congrArg (B p w) hf.symm
      _ = B p r f := (omegaHaarCompletion_reminimize_selfAdjoint p e w f).symm
      _ = 𝟘 := hr
  apply native_perp_fixed p b d hd c f hw
  have ha := r249_eta_angleMode p b d hd₀ [c]
  have he := ha.2
  unfold omegaHaarAngle at he
  rw [ha.1] at he
  unfold partner
  rw [he,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left]
  change B p r f + -(ofQ (r249Lambda b d (Word.depth [c])) * B p w f) = 𝟘
  rw [hr,hw,mul_zero,neg_zero,add_zero]

theorem left_visible_column (p : N) (b d m : TreeN) (hd : TreeN.PathLT b d)
    (hm : TreeN.PathLE d m) (c : Child (r248Arity b)) :
    let a := r249Base p b
    let e := r249Deep p b d [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d (TreeN.le_of_lt hd) c
    let rho := ofQ (r249M b * inv (r249P b))
    W p a e (W p a e y) =
      A p (S p rho (W p a e (W p a e r))) (D p y (S p rho r)) := by
  dsimp only
  have hh := first_square_visible_remainder p b d m hd hm c
  rw [← diff_add p (StarOverlap.visible p b d (TreeN.le_of_lt hd) c)
    (S p (ofQ (r249M b * inv (r249P b))) (p3bPathProjection p b d [c]))] at *
  dsimp only at hh
  rw [step_add,step_add,step_scale,step_scale]
  rw [diff_add] at hh ⊢
  rw [hh]

theorem right_old_columns (p : N) (b d m : TreeN) (hd : TreeN.PathLE b d)
    (hm : TreeN.PathLT d m) (c : Child (r248Arity b)) :
    let w := r249Eta p b [c]
    let r := p3bPathProjection p b d [c]
    let y := StarOverlap.visible p b d hd c
    let T := middle p b d m c
    T (T w) = A p (T (T y)) (D p w y) ∧
    T (T r) = A p (T (T y)) (D p r y) := by
  let w := r249Eta p b [c]
  let r := p3bPathProjection p b d [c]
  let y := StarOverlap.visible p b d hd c
  let T := middle p b d m c
  have hk := middle_defect_fixes p b d m hd hm c
  have hr : T (T r) = A p (T (T y)) (D p r y) := by
    calc
      _ = T (T (A p y (D p r y))) := by rw [diff_add]
      _ = _ := by unfold T; rw [middle_add,middle_add,hk.2]
  refine ⟨?_, hr⟩
  calc
    _ = T (T (A p r (D p w r))) := by rw [diff_add]
    _ = A p (T (T r)) (D p w r) := by unfold T; rw [middle_add,middle_add,hk.1]
    _ = _ := by
      rw [hr,omegaHaarCompletion_add_assoc]
      apply omegaHaarCompletion_pair_ext p
      intro q
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        add_assoc,add_left_comm (B p q r)]
      have hh : B p q r + (B p q w + -B p q r) = B p q w := by
        rw [add_left_comm,add_neg_cancel,add_zero]
      rw [hh,add_comm (-B p q y)]

end LocalStar.Rootless.NativeCompoundCouplings
