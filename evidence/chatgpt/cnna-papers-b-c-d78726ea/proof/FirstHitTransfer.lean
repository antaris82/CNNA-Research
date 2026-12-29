import Rootless_Global.G312FirstHitSupremum
import Phase3_0212.CL101Spectral

open CSR CRing TField TreeR LocalStar.Rootless

namespace PaperB

def GapDecision (p : TreeN → Bool) : Prop :=
    c101Tie (markovReal QStar p) ∨ 𝟘 < c101Gap (markovReal QStar p)

theorem gap_split (p : TreeN → Bool) :
    GapDecision p ↔ ((∃ n, p n = true) ∨ ∀ n, p n = false) := by
    unfold GapDecision
    rw [c101_tie_iff, c101_gap_eq, c101_positive_iff, c101_zero_iff]
    exact or_comm

theorem transfer (p : TreeN → Bool) :
    (Nonempty (OmegaCertifiedCut (omegaFirstHitData p)) ↔ GapDecision p) ∧
    (omegaFiniteGradient TreeN.zero (omegaFirstHitData p) ↔ GapDecision p) ∧
    (Nonempty (TreeR.SupData
        (OmegaRealSampleEnergySet (fun v => TreeR.ofQ (omegaFirstHitData p v)))) ↔
        GapDecision p) := by
    have hg := (gap_split p).symm
    exact ⟨(omegaFirstHit_certificate_iff_decision p).trans hg,
        (omegaFirstHit_finiteGradient_iff_decision p).trans hg,
        (omegaFirstHit_SupData_iff_decision p).trans hg⟩

theorem regional (p : TreeN → Bool) (strong tight : Prop)
    (hs : strong ↔ ((∃ n, p n = true) ∨ ∀ n, p n = false))
    (ht : tight ↔ strong) :
    (GapDecision p ↔ strong) ∧ (GapDecision p ↔ tight) := by
    have h := (gap_split p).trans hs.symm
    exact ⟨h,h.trans ht.symm⟩

end PaperB
