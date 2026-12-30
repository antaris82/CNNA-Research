import Rootless_F0_A0.PrimitiveOmegaCore

namespace LocalStar.Rootless.OmegaDirection

local notation "o" => TreeN.zero
local notation "N" => OmegaNode TreeN.zero

theorem two_children (v : N) :
    omegaStep o v o ≠ omegaStep o v (TreeN.succ o) := fun h =>
    TreeN.succ_ne_zero o (omega_child_edge_unique o h).2.symm

/-- At no vertex can an injective self-map of Ω turn its first two outgoing edges around. -/
theorem no_local_reversal (f : N → N) (hi : ∀ x y, f x = f y → x = y) (v : N) :
    ¬ (omegaParent o (f v) = f (omegaStep o v o) ∧
       omegaParent o (f v) = f (omegaStep o v (TreeN.succ o))) := fun h =>
    two_children v (hi _ _ (h.1.symm.trans h.2))

/-- Hence no injective self-map reverses every edge of Ω. -/
theorem no_reversal (v : N) : ¬ ∃ f : N → N,
    (∀ x y, f x = f y → x = y) ∧
    (∀ w c, omegaParent o (f w) = f (omegaStep o w c)) := fun ⟨f, hi, hr⟩ =>
    no_local_reversal f hi v ⟨hr v o, hr v (TreeN.succ o)⟩

end LocalStar.Rootless.OmegaDirection

#print axioms LocalStar.Rootless.OmegaDirection.two_children
#print axioms LocalStar.Rootless.OmegaDirection.no_local_reversal
#print axioms LocalStar.Rootless.OmegaDirection.no_reversal
