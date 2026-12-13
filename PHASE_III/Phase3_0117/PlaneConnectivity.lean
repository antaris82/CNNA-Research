import Phase3_0100.GlobalCommutant
import Phase3_0116.AngleBridge
import Phase3_0116.EscapeBank

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g
local notation "η" => p3cxEtaAt g

theorem p3do_eta_at_nonzero (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) (w : R248Word a.b) :
    η a (c :: w) ≠ Z := by
  intro h
  have hn := p3cx_eta_at_rank_normalized g a c w
  rw [h,omegaHaarCompletion_pair_zero_right,mul_zero] at hn
  exact TreeR.zero_ne_one hn

theorem p3do_eta_root_overlap_at (a : OmegaHaarAnchorIndex) (c d : Child (r248Arity a.b)) :
    B (η a [c]) (η a [d]) ≠ 𝟘 := by
  rw [p3cx_eta_at_pair]
  exact p3cw_eta_root_overlap a.root a.b c d

theorem p3do_eta_parent_overlap_at (a : OmegaHaarAnchorIndex) (c d : Child (r248Arity a.b)) (w : R248Word a.b) :
    B (η a (c :: d :: w)) (η a (d :: w)) ≠ 𝟘 := by
  rw [p3cx_eta_at_pair]
  exact p3cw_eta_parent_overlap a.root a.b c d w

theorem p3do_nested_eta_fixed (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d) (w : R248Word a.b) :
    P d (η a w) = η a w := by
  calc
    _ = P d (P a (η a w)) := congrArg (P d) (p3cx_eta_at_fixed g a w).symm
    _ = P a (η a w) := omegaHaarCompletion_reminimize_nested_up g a d h _
    _ = η a w := p3cx_eta_at_fixed g a w

theorem p3do_nested_eta_overlap_not_all_zero (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (c : Child (r248Arity a.b)) (w : R248Word a.b) :
    ¬ (∀ (e : Child (r248Arity d.b)) (v : R248Word d.b), B (η a (c :: w)) (η d (e :: v)) = 𝟘) := by
  intro hz
  exact p3do_eta_at_nonzero g a c w
    (p3cx_eta_at_total g d _ (p3do_nested_eta_fixed g a d h _) hz)

theorem p3do_eta_next_cross_image (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) (w : R248Word a.b) :
    ∃ x : H, omegaHaarCompletion_commutator g a (r249Deep a.root a.b (TreeN.succ a.b) (c :: w)) x = η a (c :: w) := by
  let D := r252RebaseData (r252PathData a.root a.b (TreeN.succ a.b) (TreeN.lt_succ_self a.b) c w) g
  change ∃ x : H, omegaHaarCompletion_commutator g (r249Base a.root a.b)
    (r249Deep a.root a.b (TreeN.succ a.b) (c :: w)) x = D.U
  apply (r252_C_image D D.U).mpr
  refine ⟨𝟙,𝟘,?_⟩
  unfold r252Plane omegaHaarSpectralPlane
  rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem p3do_all_eta_total (u : H)
    (h : ∀ (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) (w : R248Word a.b), B u (η a (c :: w)) = 𝟘) : u = Z := by
  apply r186AllProjectors_zero g u
  intro a
  apply p3cx_eta_at_total g a (P a u) (omegaHaarCompletion_reminimize_idem g a u)
  intro c w
  rw [omegaHaarCompletion_reminimize_selfAdjoint,p3cx_eta_at_fixed]
  exact h a c w

theorem p3do_bank_lower_nested (o : OmegaNode TreeN.zero) (b : TreeN)
    (c i j : Child (r248Arity b)) (n : TreeN) :
    OmegaHaarAnchorLE ⟨cnnaEscapeRoot o b c (cnnaBankWord i j n), b⟩ ⟨o,b⟩ := by
  refine ⟨TreeN.le_refl _, ?_⟩
  apply (omegaSelectedWordReach_iff_image TreeN.zero o (r248Arity b) _).mpr
  exact ⟨appL (cnnaBankWord i j n) [c], rfl⟩

theorem p3do_rebased_residual_commutator (o : OmegaNode TreeN.zero) (b d : TreeN)
    (h : TreeN.PathLE b d) (c : Child (r248Arity b)) :
    omegaHaarCompletion_commutator g (r249Base o b) (r249Deep o b d [c])
      (η ⟨o,b⟩ [c]) = omegaHaarCompletion_neg g (cnna113ResidualAt g o b d h c) := by
  have he := congrArg (omegaHaarCompletion_rebase o g) (p3dn_residual_at_commutator o b d h c)
  rw [r252_rebase_commutator,omegaHaarCompletion_rebase_neg] at he
  have hr : omegaHaarCompletion_rebase o g (cnna113ResidualAt o o b d h c) = cnna113ResidualAt g o b d h c := by
    unfold cnna113ResidualAt
    rw [omegaHaarCompletion_rebase_comp]
  rw [hr] at he
  exact he


end
end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3do_eta_at_nonzero
#print axioms LocalStar.Rootless.p3do_eta_root_overlap_at
#print axioms LocalStar.Rootless.p3do_eta_parent_overlap_at
#print axioms LocalStar.Rootless.p3do_nested_eta_fixed
#print axioms LocalStar.Rootless.p3do_nested_eta_overlap_not_all_zero
#print axioms LocalStar.Rootless.p3do_eta_next_cross_image
#print axioms LocalStar.Rootless.p3do_all_eta_total

#print axioms LocalStar.Rootless.p3do_bank_lower_nested
#print axioms LocalStar.Rootless.p3do_rebased_residual_commutator
