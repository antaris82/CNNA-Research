import Rootless_Global.G565HaarResponseIteration

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem omegaHaarCompletion_rebase_add (p t : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_add p A B) =
      omegaHaarCompletion_add t (omegaHaarCompletion_rebase p t A) (omegaHaarCompletion_rebase p t B) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective t
  rw [omegaHaarCompletion_rebase_pinned,omegaHaarCompletion_add_pinned,omegaPinnedRealRebase_add,
    omegaHaarCompletion_add_pinned,omegaHaarCompletion_rebase_pinned,omegaHaarCompletion_rebase_pinned]

theorem omegaHaarCompletion_rebase_neg (p t : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_neg p A) =
      omegaHaarCompletion_neg t (omegaHaarCompletion_rebase p t A) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective t
  rw [omegaHaarCompletion_rebase_pinned,omegaHaarCompletion_neg_pinned,omegaPinnedRealRebase_neg,
    omegaHaarCompletion_neg_pinned,omegaHaarCompletion_rebase_pinned]

theorem omegaHaarCompletion_rebase_scale (p t : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_scale p r A) =
      omegaHaarCompletion_scale t r (omegaHaarCompletion_rebase p t A) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective t
  rw [omegaHaarCompletion_rebase_pinned,omegaHaarCompletion_scale_pinned,omegaPinnedRealRebase_scale,
    omegaHaarCompletion_scale_pinned,omegaHaarCompletion_rebase_pinned]

theorem omegaHaarCompletion_rebase_difference (p t : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_difference p A B) =
      omegaHaarCompletion_difference t (omegaHaarCompletion_rebase p t A) (omegaHaarCompletion_rebase p t B) := by
  unfold omegaHaarCompletion_difference
  rw [omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_neg]

theorem omegaHaarCompletion_reflection_rebase (p t : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_reflection p a A) =
      omegaHaarCompletion_reflection t a (omegaHaarCompletion_rebase p t A) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_rebase_difference,omegaHaarCompletion_rebase_scale,omegaHaarCompletion_reminimize_rebase]

theorem omegaHaarCompletion_responseStep_rebase (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_responseStep p a d A) =
      omegaHaarCompletion_responseStep t a d (omegaHaarCompletion_rebase p t A) := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reflection_rebase p t a,omegaHaarCompletion_reflection_rebase p t d]

theorem omegaHaarCompletion_responseIterate_rebase (p t : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_rebase p t (omegaHaarCompletion_responseIterate p a d n A) =
      omegaHaarCompletion_responseIterate t a d n (omegaHaarCompletion_rebase p t A) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change omegaHaarCompletion_rebase p t (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) A) =
      omegaHaarCompletion_responseIterate t a d (TreeN.succ n) (omegaHaarCompletion_rebase p t A)
    rw [omegaHaarCompletion_responseIterate_succ p a d,omegaHaarCompletion_responseIterate_succ t a d,
      omegaHaarCompletion_responseStep_rebase,ih]

theorem omegaHaarCompletion_commutator_disjoint_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) ∨
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n))) :
    omegaHaarCompletion_commutator p a d A = omegaHaarCompletion_zero p := by
  unfold omegaHaarCompletion_commutator
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mpr
  rw [omegaHaarCompletion_reminimize_disjoint_zero p a d A h,
    omegaHaarCompletion_reminimize_disjoint_zero p d a A (fun e => (h e).elim Or.inr Or.inl)]

theorem omegaHaarCompletion_responseStep_square_fixed_iff (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseStep p a d A) = A ↔
      omegaHaarCompletion_commutator p a d A = omegaHaarCompletion_zero p := by
  rw [← omegaHaarCompletion_responseStep_reverse_eq_iff p a d A]
  constructor
  · intro h
    have he := congrArg (omegaHaarCompletion_responseStep p d a) h
    rw [omegaHaarCompletion_responseStep_inverse p a d] at he
    exact he
  · intro h
    calc
      omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseStep p a d A) =
        omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseStep p d a A) := congrArg (omegaHaarCompletion_responseStep p a d) h
      _ = A := omegaHaarCompletion_responseStep_inverse p d a A

end Rootless
end LocalStar
