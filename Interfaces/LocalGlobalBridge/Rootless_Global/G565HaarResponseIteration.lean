import Rootless_Global.G564HaarReversibleResponseStep
import Rootless_Global.G562HaarConcreteNoncommutativity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarCompletion_responseIterate (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (A : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  UnaryPath.iterate (omegaHaarCompletion_responseStep p a d) n A

theorem omegaHaarCompletion_responseIterate_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseIterate p a d TreeN.zero A = A := rfl

theorem omegaHaarCompletion_responseIterate_succ (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseIterate p a d (TreeN.succ n) A =
      omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseIterate p a d n A) := rfl

theorem omegaHaarCompletion_responseIterate_add (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (m n : TreeN) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseIterate p a d (m+n) A =
      omegaHaarCompletion_responseIterate p a d m (omegaHaarCompletion_responseIterate p a d n A) := by
  induction m with
  | nil => rfl
  | cons u m ih =>
    cases u
    change omegaHaarCompletion_responseIterate p a d (TreeN.succ (m+n)) A =
      omegaHaarCompletion_responseIterate p a d (TreeN.succ m) (omegaHaarCompletion_responseIterate p a d n A)
    rw [omegaHaarCompletion_responseIterate_succ,omegaHaarCompletion_responseIterate_succ,ih]

theorem omegaHaarCompletion_responseIterate_pair (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (A B : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_responseIterate p a d n A)
      (omegaHaarCompletion_responseIterate p a d n B) = omegaHaarCompletion_pair p A B := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change omegaHaarCompletion_pair p (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) A)
      (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) B) = _
    rw [omegaHaarCompletion_responseIterate_succ p a d n A,omegaHaarCompletion_responseIterate_succ p a d n B,
      omegaHaarCompletion_responseStep_pair,ih]

theorem omegaHaarCompletion_responseIterate_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (omegaHaarCompletion_responseIterate p a d n A) = omegaHaarCompletion_energy p A := by
  rw [← omegaHaarCompletion_pair_self p (omegaHaarCompletion_responseIterate p a d n A),
    omegaHaarCompletion_responseIterate_pair,omegaHaarCompletion_pair_self]

theorem omegaHaarCompletion_responseIterate_inverse (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseIterate p d a n (omegaHaarCompletion_responseIterate p a d n A) = A := by
  induction n generalizing A with
  | nil => rfl
  | cons u n ih =>
    cases u
    change omegaHaarCompletion_responseIterate p d a (TreeN.succ n)
      (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) A) = A
    have h : TreeN.succ n = n + TreeN.one := by
      change TreeN.succ n = n + TreeN.succ TreeN.zero
      rw [TreeN.add_succ,TreeN.add_zero]
    calc
      _ = omegaHaarCompletion_responseIterate p d a (n+TreeN.one)
          (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) A) :=
        congrArg (fun k => omegaHaarCompletion_responseIterate p d a k
          (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) A)) h
      _ = omegaHaarCompletion_responseIterate p d a n
          (omegaHaarCompletion_responseIterate p d a TreeN.one
            (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) A)) :=
        omegaHaarCompletion_responseIterate_add p d a n TreeN.one _
      _ = A := by
        change omegaHaarCompletion_responseIterate p d a n
          (omegaHaarCompletion_responseStep p d a (omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseIterate p a d n A))) = A
        rw [omegaHaarCompletion_responseStep_inverse,ih]

theorem omegaHaarCompletion_has_nontrivial_responseStep (o : OmegaNode TreeN.zero) :
    ∃ a d : OmegaHaarAnchorIndex, ∃ A : OmegaHaarNamedEnergyCompletion o,
      omegaHaarCompletion_responseStep o a d A ≠ A ∧
      omegaHaarCompletion_responseStep o a d A ≠ omegaHaarCompletion_responseStep o d a A := by
  obtain ⟨a,d,A,h⟩ := omegaHaarCompletion_has_noncommuting_sectors o
  exact ⟨a,d,A,omegaHaarCompletion_responseStep_ne_self_of_commutator o a d A h,
    fun he => h ((omegaHaarCompletion_responseStep_reverse_eq_iff o a d A).mp he)⟩

end Rootless
end LocalStar
