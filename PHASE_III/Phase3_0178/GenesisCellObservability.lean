import Phase3_0105.Memory
import Phase3_0148.ResponseComplementNet
import Rootless_Global.G564HaarReversibleResponseStep
import LocalStar.PolyIdentity

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => omegaHaarCompletion_reflection
local notation "U" => omegaHaarCompletion_responseStep
local notation "Q" => omegaHaarCompletion_residual

theorem ff_cell_nested_complement_idem (p : N) (a d : OmegaHaarAnchorIndex)
    (hd : OmegaHaarAnchorLE d a) (x : H p) :
    p3netDelta p a d (p3netDelta p a d x) = p3netDelta p a d x := by
  unfold p3netDelta
  rw [omegaHaarCompletion_reminimize_difference p a,
    omegaHaarCompletion_reminimize_difference p d,
    omegaHaarCompletion_reminimize_idem p a,
    omegaHaarCompletion_reminimize_nested_up p d a hd,
    omegaHaarCompletion_reminimize_nested_down p d a hd,
    omegaHaarCompletion_reminimize_idem p d]
  rw [show D p (P p d x) (P p d x) = Z p from
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    p3gp_difference_zero_right]

private def ffCellV0 : PE := PE.var TreeN.zero
private def ffCellV1 : PE := PE.var TreeN.one
private def ffCellV2 : PE := PE.var (TreeN.succ TreeN.one)

private theorem ffCellWordCert : polyCheck
    (((PE.one+PE.one)*(PE.one+PE.one))*ffCellV0 +
      (-((PE.one+PE.one)*ffCellV1) + (-((PE.one+PE.one)*ffCellV0)+ffCellV2)))
    (ffCellV2 + -((PE.one+PE.one)*(ffCellV1 + -ffCellV0))) = true := by
  decide +kernel

theorem ff_cell_complement_word (p : N) (a d : OmegaHaarAnchorIndex)
    (hd : OmegaHaarAnchorLE d a) (x : H p) :
    U p a d x = D p x (S p omegaRealTwo (p3netDelta p a d x)) := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_responseStep_pair_expand,
    omegaHaarCompletion_reminimize_nested_up p d a hd,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right]
  unfold p3netDelta
  rw [omegaHaarCompletion_pair_difference_right]
  unfold omegaRealTwo
  exact polyCheck_sound (ρ := lookup [B p y (P p d x), B p y (P p a x), B p y x]) ffCellWordCert

private theorem ffCell_reflection_fixed (p : N) (a : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) : R p a x = x := by
  apply omegaHaarCompletion_pair_ext p
  intro y
  rw [omegaHaarCompletion_pair_reflection_right,hx,omegaRealTwo_mul_eq_add,
    add_assoc,add_neg_cancel,add_zero]

private def ffCellV3 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.one))

private theorem ffCellResidualCert : polyCheck
    ((ffCellV0 + -ffCellV1) + -(ffCellV2 + -ffCellV3))
    ((ffCellV0 + -ffCellV2) + -(ffCellV1 + -ffCellV3)) = true := by
  decide +kernel

private theorem ffCell_residual_difference (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    Q p a (D p x y) = D p (Q p a x) (Q p a y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (D p (D p x y) (P p a (D p x y))) =
    B p z (D p (D p x (P p a x)) (D p y (P p a y)))
  rw [omegaHaarCompletion_reminimize_difference]
  simp only [omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (ρ := lookup [B p z x,B p z y,B p z (P p a x),B p z (P p a y)]) ffCellResidualCert

private theorem ffCell_response_difference (p : N) (a d : OmegaHaarAnchorIndex) (x y : H p) :
    U p a d (D p x y) = D p (U p a d x) (U p a d y) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [← omegaHaarCompletion_responseStep_reverseAdjoint p d a z (D p x y),
    omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a z x,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a z y,
    omegaHaarCompletion_pair_difference_right]

private theorem ffCell_difference_residual (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    D p (P p a x) (Q p a x) = R p a x := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  change B p z (D p (P p a x) (D p x (P p a x))) = B p z (R p a x)
  rw [omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_reflection_right,
    omegaRealTwo_mul_eq_add,neg_add,neg_neg,add_comm (-(B p z x)) (B p z (P p a x)),← add_assoc]

private theorem ffCell_sandwich (p : N) (a d : OmegaHaarAnchorIndex) (x : H p) :
    U p a d (R p a (U p a d x)) = R p a x := by
  change R p a (R p d (R p a (R p a (R p d x)))) = R p a x
  rw [omegaHaarCompletion_reflection_involution p a,
    omegaHaarCompletion_reflection_involution p d]

theorem ff_cell_cross_intertwine (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) :
    Q p a (U p a d (P p a (U p a d x))) =
      Q p a (U p a d (Q p a (U p a d x))) := by
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mp
  rw [← ffCell_residual_difference p a,
    ← ffCell_response_difference p a d,ffCell_difference_residual p a,
    ffCell_sandwich p a d,ffCell_reflection_fixed p a x hx]
  change D p x (P p a x) = Z p
  rw [hx]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem ff_cell_dark_two_cycle (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (hy : P p a (U p a d x) = U p a d x) :
    U p a d (U p a d x) = x := by
  have hr : R p a (U p a d x) = U p a d x := ffCell_reflection_fixed p a _ hy
  have hq : R p d (U p a d x) = x := by
    calc
      R p d (U p a d x) = R p d (R p a (U p a d x)) := congrArg (R p d) hr.symm
      _ = x := omegaHaarCompletion_responseStep_inverse p a d x
  change R p a (R p d (U p a d x)) = x
  rw [hq]
  exact ffCell_reflection_fixed p a x hx

theorem ff_cell_dark_full_orbit (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (hy : P p a (U p a d x) = U p a d x) (n : TreeN) :
    P p a (cnnaMemory_iter p (U p a d) n x) = cnnaMemory_iter p (U p a d) n x ∧
    P p a (U p a d (cnnaMemory_iter p (U p a d) n x)) =
      U p a d (cnnaMemory_iter p (U p a d) n x) := by
  induction n with
  | nil => exact ⟨hx,hy⟩
  | cons u n ih =>
    cases u
    change P p a (U p a d (cnnaMemory_iter p (U p a d) n x)) =
      U p a d (cnnaMemory_iter p (U p a d) n x) ∧
      P p a (U p a d (U p a d (cnnaMemory_iter p (U p a d) n x))) =
        U p a d (U p a d (cnnaMemory_iter p (U p a d) n x))
    refine ⟨ih.2, ?_⟩
    rw [ff_cell_dark_two_cycle p a d _ ih.1 ih.2]
    exact ih.1

theorem ff_cell_dark_projected_orbit (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (hy : P p a (U p a d x) = U p a d x) (n : TreeN) :
    cnnaMemory_iter p (fun y => P p a (U p a d y)) n x =
      cnnaMemory_iter p (U p a d) n x := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change P p a (U p a d (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x)) =
      U p a d (cnnaMemory_iter p (U p a d) n x)
    rw [ih]
    exact (ff_cell_dark_full_orbit p a d x hx hy n).2

theorem ff_cell_dark_no_fresh_emission (p : N) (a d : OmegaHaarAnchorIndex) (x : H p)
    (hx : P p a x = x) (hy : P p a (U p a d x) = U p a d x) (n : TreeN) :
    omegaHaarCompletion_residual p a (U p a d
      (cnnaMemory_iter p (fun y => P p a (U p a d y)) n x)) = Z p := by
  rw [ff_cell_dark_projected_orbit p a d x hx hy n]
  change D p (U p a d (cnnaMemory_iter p (U p a d) n x))
    (P p a (U p a d (cnnaMemory_iter p (U p a d) n x))) = Z p
  rw [(ff_cell_dark_full_orbit p a d x hx hy n).2]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_cell_nested_complement_idem
#print axioms LocalStar.Rootless.ff_cell_complement_word
#print axioms LocalStar.Rootless.ff_cell_cross_intertwine
#print axioms LocalStar.Rootless.ff_cell_dark_two_cycle
#print axioms LocalStar.Rootless.ff_cell_dark_full_orbit
#print axioms LocalStar.Rootless.ff_cell_dark_projected_orbit
#print axioms LocalStar.Rootless.ff_cell_dark_no_fresh_emission
