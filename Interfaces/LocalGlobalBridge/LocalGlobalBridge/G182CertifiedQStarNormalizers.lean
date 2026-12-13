import LocalGlobalBridge.G181CanonicalJunctionFoldBridge
import Rootless_Global.G172ConstructiveFiniteOmegaSolver

open CSR CRing TField TOField TreeQ ListOps

namespace LocalStar
namespace Rootless

/-- Quotient representative reconstructed from the existing intrinsic
    normal form. `canonQ` already performs nf; a second nf is redundant. -/
def omegaQCanon (x : QStar) : QStar :=
  TreeQ.ofF (RatNF.canonQ x)

theorem omegaQCanon_eq (x : QStar) : omegaQCanon x = x :=
  RatNF.ofF_canonQ x

theorem omegaQCanon_idem (x : QStar) :
    omegaQCanon (omegaQCanon x) = omegaQCanon x := by
  rw [omegaQCanon_eq]

/-- Quotient-valued arithmetic with the canonical Frac representation
    reconstructed after every operation. This is a runtime strategy, not
    a new rational carrier or field structure. -/
def omegaQCanonicalAdd (x y : QStar) : QStar :=
  TreeQ.ofF (RatNF.canonicalAdd x y)

theorem omegaQCanonicalAdd_eq (x y : QStar) :
    omegaQCanonicalAdd x y = x + y :=
  RatNF.canonicalAdd_represents x y

def omegaQCanonicalMul (x y : QStar) : QStar :=
  TreeQ.ofF (RatNF.canonicalMul x y)

theorem omegaQCanonicalMul_eq (x y : QStar) :
    omegaQCanonicalMul x y = x * y :=
  RatNF.canonicalMul_represents x y

def omegaQCanonicalNeg (x : QStar) : QStar :=
  TreeQ.ofF (RatNF.canonicalNeg x)

theorem omegaQCanonicalNeg_eq (x : QStar) :
    omegaQCanonicalNeg x = -x :=
  RatNF.canonicalNeg_represents x

def omegaQCanonicalInv (x : QStar) : QStar :=
  TreeQ.ofF (RatNF.canonicalInv x)

theorem omegaQCanonicalInv_eq (x : QStar) :
    omegaQCanonicalInv x = TreeQ.invQ x :=
  RatNF.canonicalInv_represents x

/-- Every component of the *existing* Thévenin profile is re-encoded.
    In particular the residual energy is not dropped. -/
def omegaQCanonicalProfile (P : OmegaTheveninProfile) : OmegaTheveninProfile :=
  { conductance := omegaQCanon P.conductance
    source := omegaQCanon P.source
    residual := omegaQCanon P.residual }

theorem omegaQCanonicalProfile_eq (P : OmegaTheveninProfile) :
    omegaQCanonicalProfile P = P := by
  cases P with
  | mk c s r =>
      simp only [omegaQCanonicalProfile, omegaQCanon_eq]

/-- Bridge to the fully normalized Frac accumulation of G181, without
    building G55's unnormalized quotient sum first. -/
def omegaQCanonicalParallelCentre (L : List OmegaTheveninProfile) : QStar :=
  TreeQ.ofF (omegaParallelCentreCanonicalFold L)

theorem omegaQCanonicalParallelCentre_eq (L : List OmegaTheveninProfile) :
    omegaQCanonicalParallelCentre L = omegaParallelCentre L :=
  omegaParallelCentreCanonicalFold_correct L

end Rootless
end LocalStar
