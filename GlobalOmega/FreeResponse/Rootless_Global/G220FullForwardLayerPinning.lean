import Rootless_Global.G219InfiniteSiblingPinning

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The full (generally infinite) forward sphere of depth `n` from `v`.
    Every child branch is retained; this is not a finite terminal list. -/
def omegaFullForwardLayer (v : OmegaNode TreeN.zero) :
    TreeN → OmegaNode TreeN.zero → Prop
  | [], x => x = v
  | _ :: n, x =>
      ∃ k : TreeN, omegaFullForwardLayer (omegaStep TreeN.zero v k) n x

theorem omegaFullForwardLayer_zero (v x : OmegaNode TreeN.zero) :
    omegaFullForwardLayer v TreeN.zero x ↔ x = v := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

theorem omegaFullForwardLayer_succ (v x : OmegaNode TreeN.zero)
    (n : TreeN) :
    omegaFullForwardLayer v (TreeN.succ n) x ↔
      ∃ k : TreeN, omegaFullForwardLayer (omegaStep TreeN.zero v k) n x := by
  constructor
  · intro h
    exact h
  · intro h
    exact h

/-- Finite-energy backward pinning from a *complete* forward sphere.
    This is a statement about all children, NOT about a finite DtN boundary. -/
theorem omegaFullForwardLayer_forces_root
    (n : TreeN) (v : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) (c E : QStar)
    (hE : omegaEnergyBound TreeN.zero U E)
    (hlayer : ∀ x, omegaFullForwardLayer v n x → U x = c) :
    U v = c := by
  induction n generalizing v with
  | nil =>
      exact hlayer v rfl
  | cons a n ih =>
      cases a
      apply omegaAllChildrenEqual_forces_parent v U c E
      · intro k
        apply ih (omegaStep TreeN.zero v k)
        intro x hx
        exact hlayer x ⟨k, hx⟩
      · exact hE

end Rootless
end LocalStar
