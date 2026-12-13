import Rootless_Global.G557HaarCompletionModuleLaws

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarCompletion_commutator (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A))
    (omegaHaarCompletion_reminimize p d (omegaHaarCompletion_reminimize p a A))

theorem omegaHaarCompletion_difference_zero_iff (p : OmegaNode TreeN.zero) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_difference p A B = omegaHaarCompletion_zero p ↔ A = B := by
  constructor
  · intro h
    apply omegaHaarNamedEnergyCompletion_pinned_injective p
    apply omegaPinnedReal_ext
    intro v
    have he := congrArg (fun X => (omegaHaarNamedEnergyCompletion_pinned p X).potential v) h
    change (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_difference p A B)).potential v =
      (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_zero p)).potential v at he
    rw [omegaHaarCompletion_difference_pinned,omegaHaarCompletion_zero_pinned] at he
    have h' := congrArg (fun t : TreeR QStar => t + (omegaHaarNamedEnergyCompletion_pinned p B).potential v) he
    change ((omegaHaarNamedEnergyCompletion_pinned p A).potential v + -(omegaHaarNamedEnergyCompletion_pinned p B).potential v) +
      (omegaHaarNamedEnergyCompletion_pinned p B).potential v = 𝟘 + (omegaHaarNamedEnergyCompletion_pinned p B).potential v at h'
    rw [LocalStar.sub_add_cancel',zero_add] at h'
    exact h'
  · intro h
    unfold omegaHaarCompletion_difference
    rw [h,omegaHaarCompletion_add_neg_cancel]

theorem omegaHaarCompletion_commutator_nested_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_commutator p a d A = omegaHaarCompletion_zero p := by
  unfold omegaHaarCompletion_commutator
  apply (omegaHaarCompletion_difference_zero_iff p _ _).mpr
  rw [omegaHaarCompletion_reminimize_nested_down p a d h,omegaHaarCompletion_reminimize_nested_up p a d h]

theorem omegaHaarCompletion_commutator_nonzero_of_edge (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) (e : OmegaOrientedEdge TreeN.zero)
    (hf : omegaHaarCompletion_reminimize p a A = A)
    (he : ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n))
    (hn : omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p d A)).potential e ≠ 𝟘) :
    omegaHaarCompletion_commutator p a d A ≠ omegaHaarCompletion_zero p := by
  intro h
  have hh := (omegaHaarCompletion_difference_zero_iff p _ _).mp h
  exact omegaHaarCompletion_reminimize_notCommute_of_edge p a d A e hf he hn hh

theorem omegaHaarCompletion_reminimize_disjoint_pair_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) ∨
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n))) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_reminimize p d B) = 𝟘 := by
  let U := (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a A)).potential
  let V := (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p d B)).potential
  have hz : ∀ F, omegaRealPrimitiveCross F U V = 𝟘 := by
    intro F
    induction F with
    | nil => rfl
    | cons e es ih =>
      change omegaRealEdgeDrop U e * omegaRealEdgeDrop V e + omegaRealPrimitiveCross es U V = 𝟘
      rw [ih,add_zero]
      cases h e with
      | inl ha =>
        change omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a A)).potential e * _ = 𝟘
        rw [omegaHaarCompletion_reminimize_omittedEdge_zero p a A e ha,zero_mul]
      | inr hd =>
        change _ * omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p d B)).potential e = 𝟘
        rw [omegaHaarCompletion_reminimize_omittedEdge_zero p d B e hd,mul_zero]
  have hc := omegaHaarCompletion_pair_converges p (omegaHaarCompletion_reminimize p a A) (omegaHaarCompletion_reminimize p d B)
  change TreeR.ConvergesTo (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V) _ at hc
  rw [show (fun n => omegaRealPrimitiveCross (omegaEdgeExhaustion n) U V) = fun _ : TreeN => 𝟘 from funext (fun n => hz (omegaEdgeExhaustion n))] at hc
  exact TreeR.limit_unique hc (omegaRealConverges_constant 𝟘)

theorem omegaHaarCompletion_reminimize_disjoint_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ e : OmegaOrientedEdge TreeN.zero,
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) ∨
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero d.root (TreeN.succ (TreeN.succ d.b)) n))) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A) = omegaHaarCompletion_zero p := by
  let B := omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A)
  apply (omegaHaarCompletion_pair_definite p B).mp
  calc
    omegaHaarCompletion_pair p B B = omegaHaarCompletion_pair p B (omegaHaarCompletion_reminimize p d A) := by
      change omegaHaarCompletion_pair p B (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_reminimize p d A)) = _
      rw [← omegaHaarCompletion_reminimize_selfAdjoint p a B,show omegaHaarCompletion_reminimize p a B = B from omegaHaarCompletion_reminimize_idem p a _]
    _ = 𝟘 := omegaHaarCompletion_reminimize_disjoint_pair_zero p a d _ A h

end Rootless
end LocalStar
