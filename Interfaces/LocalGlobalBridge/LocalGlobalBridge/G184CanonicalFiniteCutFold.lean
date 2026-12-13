import LocalGlobalBridge.G182CertifiedQStarNormalizers
import Rootless_Global.G86AllBranchCutGluing

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Right-associated finite sum with a canonical representative after each
    addition. No unnormalized QStar sum is constructed as an intermediate. -/
def omegaCanonicalSumL {α : Type} : List α → (α → QStar) → QStar
  | [], _ => 𝟘
  | x :: xs, f => omegaQCanonicalAdd (f x) (omegaCanonicalSumL xs f)

/-- The canonical fold has exactly the original mathematical value. -/
theorem omegaCanonicalSumL_eq_sumL {α : Type}
    (L : List α) (f : α → QStar) :
    omegaCanonicalSumL L f = sumL L f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      change omegaQCanonicalAdd (f x) (omegaCanonicalSumL xs f) =
        f x + sumL xs f
      rw [omegaQCanonicalAdd_eq, ih]

/-- Direct canonical evaluator of the primitive finite-cut potential.
    The summands remain primitive unit-edge cut potentials, not new weights. -/
def omegaCanonicalCutSum
    (a : QStar)
    (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (x : OmegaNode TreeN.zero) : QStar :=
  omegaQCanonicalAdd a
    (omegaCanonicalSumL C (fun p =>
      omegaPrimitiveCutPotential p.1.1 p.1.2 𝟘 p.2 x))

/-- Compatibility with the original `omegaFiniteCutSum` on all cuts. -/
theorem omegaCanonicalCutSum_eq
    (a : QStar)
    (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (x : OmegaNode TreeN.zero) :
    omegaCanonicalCutSum a C x = omegaFiniteCutSum a C x := by
  unfold omegaCanonicalCutSum omegaFiniteCutSum
  rw [omegaQCanonicalAdd_eq, omegaCanonicalSumL_eq_sumL]

/-- Glue with normalizing additions both at the anchor and on its cut list. -/
def omegaCanonicalCutGlue
    (w : OmegaNode TreeN.zero) (t : QStar)
    (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (x : OmegaNode TreeN.zero) : QStar :=
  omegaCanonicalCutSum
    (omegaQCanonicalAdd t
      (omegaQCanonicalNeg (omegaCanonicalCutSum 𝟘 C w))) C x

/-- The canonical evaluator changes only representation, not the potential. -/
theorem omegaCanonicalCutGlue_eq
    (w : OmegaNode TreeN.zero) (t : QStar)
    (C : List (OmegaOrientedEdge TreeN.zero × QStar))
    (x : OmegaNode TreeN.zero) :
    omegaCanonicalCutGlue w t C x = omegaFiniteCutGlue w t C x := by
  unfold omegaCanonicalCutGlue omegaFiniteCutGlue
  rw [omegaCanonicalCutSum_eq, omegaQCanonicalAdd_eq,
    omegaQCanonicalNeg_eq, omegaCanonicalCutSum_eq]

end Rootless
end LocalStar
