import FirstHitTransfer
import Phase3_0222.CL220RegionalLogic
open CSR CRing TField TreeR LocalStar.Rootless
namespace ClaudeCheck
/-- Theorem 1 of Paper B with all parts joined, no hypotheses left. -/
theorem transfer_all (z : TreeZ) (b : Bool) (p : TreeN → Bool) :
    ((Nonempty (OmegaCertifiedCut (omegaFirstHitData p)) ↔ PaperB.GapDecision p) ∧
     (omegaFiniteGradient TreeN.zero (omegaFirstHitData p) ↔ PaperB.GapDecision p) ∧
     (Nonempty (TreeR.SupData
        (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (omegaFirstHitData p v)))) ↔ PaperB.GapDecision p)) ∧
    (PaperB.GapDecision p ↔ ∃ x, OmegaHaarCompletionConverges (OmegaNode.spine z) (RegionalLogic.prepare z b p) x) ∧
    (PaperB.GapDecision p ↔ ∃ x, RegionalLogic.CommonReadout z b p x ∧ RegionalLogic.TightReadout z b x) :=
  ⟨PaperB.transfer p, PaperB.regional p _ _ (RegionalLogic.strong_iff_split z b p)
    (RegionalLogic.tight_realization_iff_strong z b p)⟩
end ClaudeCheck
#print axioms ClaudeCheck.transfer_all
