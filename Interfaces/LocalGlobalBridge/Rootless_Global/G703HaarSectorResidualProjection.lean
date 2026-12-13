import Rootless_Global.G702HaarResponseRankOne

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r184ResidualExpr (a l r : OmegaHaarAnchorIndex) : R181ResponseExpr :=
  .sum (.sector a) (.scale (-𝟙) (.sum (.sector l) (.sector r)))

def r184Residual (p : OmegaNode TreeN.zero) (a l r : OmegaHaarAnchorIndex) (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p a U)
    (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p l U) (omegaHaarCompletion_reminimize p r U))

theorem r184Scale_minusOne (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_scale p (-𝟙) U = omegaHaarCompletion_neg p U := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]

theorem r184Residual_eval (p : OmegaNode TreeN.zero) (a l r : OmegaHaarAnchorIndex) (U : OmegaHaarNamedEnergyCompletion p) :
    r181ResponseEval p (r184ResidualExpr a l r) U = r184Residual p a l r U := by
  change omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p a U)
    (omegaHaarCompletion_scale p (-𝟙) (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p l U) (omegaHaarCompletion_reminimize p r U))) = _
  rw [r184Scale_minusOne] <;> rfl

theorem r184Residual_parent_fixed (p : OmegaNode TreeN.zero) (a l r : OmegaHaarAnchorIndex)
    (hl : OmegaHaarAnchorLE l a) (hr : OmegaHaarAnchorLE r a) (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_reminimize p a (r184Residual p a l r U) = r184Residual p a l r U := by
  unfold r184Residual
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
    omegaHaarCompletion_reminimize_nested_up p l a hl,omegaHaarCompletion_reminimize_nested_up p r a hr]

theorem r184Residual_left_zero (p : OmegaNode TreeN.zero) (a l r : OmegaHaarAnchorIndex)
    (hl : OmegaHaarAnchorLE l a) (U : OmegaHaarNamedEnergyCompletion p)
    (hd : ∀ e : OmegaOrientedEdge TreeN.zero,
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero l.root (TreeN.succ (TreeN.succ l.b)) n)) ∨
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero r.root (TreeN.succ (TreeN.succ r.b)) n))) :
    omegaHaarCompletion_reminimize p l (r184Residual p a l r U) = omegaHaarCompletion_zero p := by
  unfold r184Residual
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_nested_down p l a hl,
    omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_disjoint_zero p l r U hd,omegaHaarCompletion_add_zero]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem r184Residual_right_zero (p : OmegaNode TreeN.zero) (a l r : OmegaHaarAnchorIndex)
    (hr : OmegaHaarAnchorLE r a) (U : OmegaHaarNamedEnergyCompletion p)
    (hd : ∀ e : OmegaOrientedEdge TreeN.zero,
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero l.root (TreeN.succ (TreeN.succ l.b)) n)) ∨
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero r.root (TreeN.succ (TreeN.succ r.b)) n))) :
    omegaHaarCompletion_reminimize p r (r184Residual p a l r U) = omegaHaarCompletion_zero p := by
  unfold r184Residual
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_nested_down p r a hr,
    omegaHaarCompletion_reminimize_disjoint_zero p r l U (fun e => (hd e).symm),omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_zero_add]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem r184Residual_idem (p : OmegaNode TreeN.zero) (a l r : OmegaHaarAnchorIndex)
    (hl : OmegaHaarAnchorLE l a) (hr : OmegaHaarAnchorLE r a) (U : OmegaHaarNamedEnergyCompletion p)
    (hd : ∀ e : OmegaOrientedEdge TreeN.zero,
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero l.root (TreeN.succ (TreeN.succ l.b)) n)) ∨
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero r.root (TreeN.succ (TreeN.succ r.b)) n))) :
    r184Residual p a l r (r184Residual p a l r U) = r184Residual p a l r U := by
  change omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p a (r184Residual p a l r U))
    (omegaHaarCompletion_add p (omegaHaarCompletion_reminimize p l (r184Residual p a l r U))
      (omegaHaarCompletion_reminimize p r (r184Residual p a l r U))) = _
  rw [r184Residual_parent_fixed p a l r hl hr,r184Residual_left_zero p a l r hl U hd,
    r184Residual_right_zero p a l r hr U hd,omegaHaarCompletion_add_zero]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

theorem r184Residual_selfAdjoint (p : OmegaNode TreeN.zero) (a l r : OmegaHaarAnchorIndex)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r184Residual p a l r U) V = omegaHaarCompletion_pair p U (r184Residual p a l r V) := by
  unfold r184Residual
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_reminimize_selfAdjoint p a U V,
    omegaHaarCompletion_reminimize_selfAdjoint p l U V,omegaHaarCompletion_reminimize_selfAdjoint p r U V]

end Rootless
end LocalStar
