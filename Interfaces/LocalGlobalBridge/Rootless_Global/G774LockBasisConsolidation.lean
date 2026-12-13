/-
Rev46 candidate (Claude): consolidation of locked heads.
Composes existing kernel-checked library theorems; status: kandidat.
-/
import Rootless_Global.G765PresentationBoundaries
import Rootless_Global.G760SigmaOneComprehension

namespace LocalStar.Rootless

/-- The pair (LPO, unique binary choice) is exactly the pair
(Σ₁-comprehension, decided Σ₁-presentability). -/
theorem r46LPO_UBC_iff_sigmaOne_decPres :
    (TreeR.LPO ∧ r29UniqueBinaryChoice) ↔
      (r35SigmaOneComprehension ∧ r36DecidedSigmaOnePresentability) :=
  ⟨fun h => ⟨r35SigmaOneComprehension_of_lpo_uniqueBinary h.1 h.2,
      r36DecidedSigmaOnePresentability_of_uniqueBinary h.2⟩,
   fun h => ⟨r35LPO_of_sigmaOneComprehension h.1,
      r36UniqueBinary_of_sigmaOne_presentability h.1 h.2⟩⟩

/-- Comparison choice and positive trace choice are one class:
both are exactly Σ₁-comprehension plus sequence lifting. -/
theorem r46ComparisonChoice_iff_positiveTrace {K : Type} [TOField K] :
    r31ComparisonChoice K ↔ r34PositiveTraceChoice K :=
  r35ComparisonChoice_iff_sigmaOne_lifting.trans r35PositiveTrace_iff_sigmaOne_lifting.symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.r46LPO_UBC_iff_sigmaOne_decPres
#print axioms LocalStar.Rootless.r46ComparisonChoice_iff_positiveTrace
