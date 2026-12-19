import Phase3_0220.CL218CrossCoupling
-- CL-218 (claim 4d64e23acefe43698f096e6daa81f780): support source candidates/CL-218/38478761abf844c7b46ccdbe631ab090/NativeStarCancellation.lean bound by sha256 in the accepted candidate's support.tsv, body verbatim; integrated as native module Phase3_0220.CL218NativeStarCancellation; import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.NativeStarCancellation
open StarOverlap CrossCoupling Energy FTree Ground

set_option maxHeartbeats 500000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "J" d => Child (r248Arity d)

def gain (d m : TreeN) : QStar :=
  inv (r249P d) * (𝟙 + -(r249M d * inv (r249M m)))

theorem gain_relation (d m : TreeN) :
    r248CEnergy d m = rho d * gain d m := by
  rw [CrossCoupling.split, gain, mul_assoc]

theorem total_coupling (b d : TreeN) :
    rho d * (r248CEnergy b d + r248Constant b d) = rho b * inv (r249P b) := by
  have hp : r249P b ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ b)
  have hd : r249P d ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ d)
  have hm : r249M d ≠ 𝟘 := TField.natCast_succ_ne_zero d
  have hs : (r249P d + -r249P b) * inv (r249P b) + 𝟙 =
      r249P d * inv (r249P b) := by
    rw [right_distrib, neg_mul, TField.mul_inv_cancel' hp, add_assoc, neg_add_cancel, add_zero]
  have hr : rho d * r249P d = r249M d := by
    unfold CrossCoupling.rho
    rw [mul_assoc, TField.inv_mul_cancel' hd, mul_one]
  rw [gap_factor]
  calc
    _ = rho d * (r248Constant b d *
        (((r249P d + -r249P b) * inv (r249P b)) + 𝟙)) := by
      apply congrArg (fun z : QStar => rho d * z)
      rw [left_distrib, mul_one]
    _ = (rho d * r249P d) * (r248Constant b d * inv (r249P b)) := by
      rw [hs, ← mul_assoc, mul_mul_mul_comm]
    _ = _ := by
      rw [hr]
      change r249M d * ((rho b * inv (r249M d)) * inv (r249P b)) = _
      rw [← mul_assoc, mul_comm (rho b), ← mul_assoc, TField.mul_inv_cancel' hm, one_mul]

theorem child_rank (o : N) (b d m : TreeN) (hm : TreeN.PathLE d m)
    (c : J b) (i j : J d) :
    P o (cut o b d m c i) (childMode o b d c j) =
    S o (ofQ (r249Amplitude d j i.idx)) (P o (cut o b d m c i) (childMode o b d c i)) := by
  let v := omegaStep TreeN.zero o c.idx
  have hj := r248C_project_ancestor o v d m hm (r249Amplitude d j)
    (r249_amp_balanced d j) i []
  have hi := r248C_project_ancestor o v d m hm (r249Amplitude d i)
    (r249_amp_balanced d i) i []
  rw [r249_coeff_normalized, r249_coeff_nil] at hj hi
  rw [r249_amp_selected, ofQ_one, omegaHaarCompletion_scale_one] at hi
  rw [← hi] at hj
  exact hj

theorem child_projected (o : N) (b d m : TreeN) (hm : TreeN.PathLE d m)
    (c : J b) (i : J d) :
    P o (r249Deep o b d [c]) (P o (cut o b d m c i) (childMode o b d c i)) =
    S o (ofQ (r248CEnergy d m)) (childMode o b d c i) := by
  let v := omegaStep TreeN.zero o c.idx
  have h := r249_ancestor_action v d m hm [] i [] (r249Amplitude d i) (r249_amp_balanced d i)
  have hv : r249Eta v d [i] = r249Eval v d [] i := by
    rw [r249_eta_cons]
    change omegaHaarCompletion_add v (S v _ (omegaHaarCompletion_zero v)) (r249Eval v d [] i) = _
    rw [omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_zero_add]
  unfold omegaHaarAngle at h
  have hb : r249Block v d [] (r249Amplitude d i) = r249Eval v d [] i := rfl
  have hw : appL (appL ([] : R248Word d) [i]) [] = [i] := rfl
  rw [hb, r249_eval_fixed, hw, hv] at h
  rw [r249_coeff_nil, r249_amp_selected, ofQ_one, one_mul] at h
  change P o (r249Base v d) (P o (r249Deep v d m [i]) (R v o (r249Eval v d [] i))) =
    S o _ (R v o (r249Eval v d [] i))
  rw [← omegaHaarCompletion_reminimize_rebase, ← omegaHaarCompletion_reminimize_rebase, h,
    omegaHaarCompletion_rebase_scale]

theorem same_residual_coupling (o : N) (b d m : TreeN)
    (hd : TreeN.PathLE b d) (hm : TreeN.PathLE d m) (c : J b) (i : J d) :
    B o (D o (r249Eta o b [c]) (p3bPathProjection o b d [c]))
      (P o (cut o b d m c i) (childMode o b d c i)) =
    ofQ (r248CEnergy d m * r248Constant b d) := by
  rw [omegaHaarCompletion_pair_difference_left]
  have h : B o (p3bPathProjection o b d [c])
      (P o (cut o b d m c i) (childMode o b d c i)) =
    ofQ (r248CEnergy d m) * cross o b d c i := by
    unfold p3bPathProjection
    rw [omegaHaarCompletion_reminimize_selfAdjoint, child_projected o b d m hm,
      omegaHaarCompletion_pair_scale_right]
    rfl
  rw [h]
  by_cases hi : TreeN.PathLT i.idx (r248Arity b)
  · let j : J b := ⟨i.idx, hi⟩
    have hj : liftChild b d hd j = i := Child.ext rfl
    have he := old_closed o b d m hd hm c j
    rw [hj] at he
    rw [he, cross_old o b d hd c i hi, ← ofQ_mul, ← ofQ_neg, ← ofQ_add]
    apply congrArg ofQ
    have hf := congrArg (fun z : QStar => z * gain d m) (total_coupling b d)
    change rho b * inv (r249P b) * gain d m + -(r248CEnergy d m * r248CEnergy b d) = _
    rw [gain_relation, ← hf, mul_assoc, mul_comm (r248CEnergy b d + r248Constant b d),
      ← mul_assoc, left_distrib, add_comm (_ * r248CEnergy b d), add_assoc, add_neg_cancel, add_zero]
  · rw [fresh o b d m hd hm c i hi, cross_fresh o b d hd c i hi, ← ofQ_mul,
      mul_neg, ← ofQ_neg, neg_neg, zero_add]

def star (o : N) (b d m : TreeN) (c : J b) (x : H o) : H o :=
  p3bFiniteLinearSum o (Child.enum (r248Arity d))
    (fun i => P o (cut o b d m c i) x) (fun _ => 𝟙)

theorem hidden_star_orthogonal (o : N) (b d m : TreeN)
    (hd : TreeN.PathLE b d) (hm : TreeN.PathLE d m) (c : J b) (j : J d) :
    B o (D o (r249Eta o b [c]) (p3bPathProjection o b d [c]))
      (star o b d m c (childMode o b d c j)) = 𝟘 := by
  let k := r248CEnergy d m * r248Constant b d
  unfold star
  rw [pair_sum o d _ _ (fun i => (r249Amplitude d j i.idx)*k)]
  · rw [sumL_mul_right]
    rw [sumL_eq_sumList, ← FinSum.sumC_eq_fold, r249_amp_balanced, zero_mul, ofQ_zero]
  · intro i
    rw [child_rank o b d m hm, omegaHaarCompletion_pair_scale_right,
      same_residual_coupling o b d m hd hm, ← ofQ_mul]

theorem hidden_visible_orthogonal (o : N) (b d : TreeN) (c : J b) (j : J d) :
    B o (D o (r249Eta o b [c]) (p3bPathProjection o b d [c]))
      (childMode o b d c j) = 𝟘 := by
  rw [omegaHaarCompletion_pair_difference_left, projected_cross]
  change cross o b d c j + -cross o b d c j = 𝟘
  exact add_neg_cancel _

theorem hidden_partner_orthogonal (o : N) (b d m : TreeN)
    (hd : TreeN.PathLE b d) (hm : TreeN.PathLE d m) (c : J b) (j : J d)
    (a t : TreeR QStar) :
    B o (D o (r249Eta o b [c]) (p3bPathProjection o b d [c]))
      (S o t (D o (S o a (childMode o b d c j))
        (star o b d m c (childMode o b d c j)))) = 𝟘 := by
  rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right, hidden_visible_orthogonal,
    hidden_star_orthogonal o b d m hd hm, mul_zero, neg_zero, add_zero, mul_zero]

theorem hidden_partner_span_orthogonal (o : N) (b d m : TreeN)
    (hd : TreeN.PathLE b d) (hm : TreeN.PathLE d m) (c : J b)
    (a t : TreeR QStar) (L : List (Child (r248Arity d))) (f : Child (r248Arity d) → TreeR QStar) :
    B o (D o (r249Eta o b [c]) (p3bPathProjection o b d [c]))
      (p3bFiniteLinearSum o L (fun j => S o t (D o (S o a (childMode o b d c j))
        (star o b d m c (childMode o b d c j)))) f) = 𝟘 := by
  induction L with
  | nil => exact omegaHaarCompletion_pair_zero_right o _
  | cons j L ih =>
    rw [show p3bFiniteLinearSum o (j::L) _ f =
      omegaHaarCompletion_add o
        (S o (f j) (S o t (D o (S o a (childMode o b d c j))
          (star o b d m c (childMode o b d c j)))))
        (p3bFiniteLinearSum o L (fun i => S o t (D o (S o a (childMode o b d c i))
          (star o b d m c (childMode o b d c i)))) f) from rfl,
      omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
      hidden_partner_orthogonal o b d m hd hm, mul_zero, zero_add, ih]

theorem residual_coupling_positive (o : N) (b d m : TreeN)
    (hd : TreeN.PathLE b d) (hm : TreeN.PathLT d m) (c : J b) (i : J d) :
    𝟘 < B o (D o (r249Eta o b [c]) (p3bPathProjection o b d [c]))
      (P o (cut o b d m c i) (childMode o b d c i)) := by
  rw [same_residual_coupling o b d m hd (TreeN.le_of_lt hm)]
  have hp : (𝟘 : QStar) < r249M b := natCast_pos (TreeN.zero_lt_succ _)
  have hn : (𝟘 : QStar) < r249M d := natCast_pos (TreeN.zero_lt_succ _)
  have hc : (𝟘 : QStar) < r248Constant b d :=
    TOField.mul_pos (TOField.mul_pos hp (r249C_iP_pos b)) (TOField.inv_pos hn)
  have h := TreeR.ofQ_lt_ofQ (TOField.mul_pos (r249C_energy_pos d m hm) hc)
  rw [ofQ_zero] at h
  exact h

end LocalStar.Rootless.NativeStarCancellation
