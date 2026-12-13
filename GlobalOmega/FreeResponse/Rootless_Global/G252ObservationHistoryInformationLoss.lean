import Rootless_Global.G251TwoContextProjectionAlgebra

open CSR CRing TField TOField

namespace LocalStar
namespace Rootless

/-! G252. Finite observation histories can lose information even when their
current context is identical. The data of which projection to apply remains
an external choice. No irreversible physical law is inferred. -/

/-- First-edge observation cannot distinguish values of the second edge. -/
theorem omegaTwoContextFirst_forgets_second (u v w : QStar) :
    omegaTwoContextFirst (u, v) = omegaTwoContextFirst (u, w) := rfl

/-- Diagonal observation cannot distinguish exchanging the two coordinates. -/
theorem omegaTwoContextDiagonal_forgets_swap (u v : QStar) :
    omegaTwoContextDiagonal (u, v) =
      omegaTwoContextDiagonal (v, u) := by
  unfold omegaTwoContextDiagonal
  rw [add_comm u v]

/-- An explicitly chosen intermediary observation changes the final
reconstruction. This is a counterexample to automatic path-independence. -/
theorem omegaTwoContext_history_order_witness :
    omegaTwoContextFirst (omegaTwoContextDiagonal (𝟘, 𝟙)) ≠
      omegaTwoContextDiagonal (omegaTwoContextFirst (𝟘, 𝟙)) :=
  omegaTwoContext_order_sensitive

/-- A selected complex operator has period four as an algebraic map.
This is NOT an intrinsic clock: the rule to apply it is not derived. -/
theorem omegaTwoContextComplexCandidate_fourth (x : QStar × QStar) :
    omegaTwoContextComplexCandidate
      (omegaTwoContextComplexCandidate
        (omegaTwoContextComplexCandidate
          (omegaTwoContextComplexCandidate x))) = x := by
  rw [omegaTwoContextComplexCandidate_square,
    omegaTwoContextComplexCandidate_square,
    neg_neg, neg_neg]

end Rootless
end LocalStar
