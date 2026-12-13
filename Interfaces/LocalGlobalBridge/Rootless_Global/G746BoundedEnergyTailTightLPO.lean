import Rootless_Global.G745HaarTailStrength
import Rootless_Global.G222CofinalFirstHitEncoding

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! # G746 — Notwendige Richtung: Schwanzdichtheit beschränkter Energie impliziert LPO

Wiederverwendet wird das First-Hit-Potential `omegaFirstHitData p` aus G222
(Energieschranke `𝟙`, Energiedichotomie auf endlichen Kantenlisten, Trefferkante
mit Kosten `𝟙` aus `omegaCofinalFirstHitEncoding`).  Der Beweis folgt
`omegaFirstHit_cutCertificate_decides` (G305), ersetzt aber das zertifizierte
Schnittsystem durch eine einzige endliche Liste aus `OmegaRealTailTight`
zur Präzision `eps one`.

Zusammen mit `r27RationalTailTight_of_lpo` (G745) ergibt sich die exakte
Äquivalenz für rationale Potentiale; zusammen mit `r27TailTight_of_lpo_lifting`
die Äquivalenz für reelle Potentiale unter `SequenceLifting`. -/

/-- Kern: Ist ein reelles Potential mit denselben Kantenkosten wie das
    First-Hit-Potential schwanzdicht, so ist `p` entschieden. -/
theorem r27FirstHit_tailTight_decides (p : TreeN → Bool)
    (V : OmegaNode TreeN.zero → TreeR QStar)
    (hV : ∀ e, omegaRealEdgeCost V e =
      TreeR.ofQ (omegaEdgeCost TreeN.zero (omegaFirstHitData p) e))
    (hT : OmegaRealTailTight V) :
    (∃ n, p n = true) ∨ (∀ n, p n = false) := by
  let k := TreeN.succ TreeN.zero
  obtain ⟨A, _, hA⟩ := hT k
  cases omegaFirstHitData_energy_dichotomy p A with
  | inl hh => exact Or.inl hh
  | inr hz =>
      apply Or.inr
      intro n
      apply TreeR.bool_false_of_ne_true
      intro hp
      obtain ⟨v, c, he⟩ := (omegaCofinalFirstHitEncoding (fun _ => [])).hit p n hp
      change omegaEdgeCost TreeN.zero (omegaFirstHitData p) (v, c) = 𝟙 at he
      have hn : ¬ InL (v, c) A := by
        intro hin
        have hle := omegaNonnegativeSummand_le_sum A
          (omegaEdgeCost TreeN.zero (omegaFirstHitData p))
          (fun e => mul_self_nonneg (omegaEdgeDrop TreeN.zero (omegaFirstHitData p) e))
          (v, c) hin
        change omegaEdgeCost TreeN.zero (omegaFirstHitData p) (v, c) ≤
          omegaEnergyOn TreeN.zero (omegaFirstHitData p) A at hle
        rw [he, hz] at hle
        exact TOField.not_lt_of_le hle (zero_lt_one (K := QStar))
      have hb := hA [(v, c)] ⟨(fun h => h.elim), trivial⟩
      change omegaRealPrimitiveExteriorCost V A (v, c) + 𝟘 ≤ TreeR.ofQ (eps k) at hb
      rw [add_zero] at hb
      unfold omegaRealPrimitiveExteriorCost at hb
      rw [memB_false hn, hV, he] at hb
      have hle : (𝟙 : QStar) ≤ eps k := TreeR.le_of_ofQ_le hb
      have hlt : eps (K := QStar) k < 𝟙 := by
        change eps (K := QStar) (TreeN.succ TreeN.zero) < 𝟙
        rw [← eps_zero]
        exact eps_succ_lt TreeN.zero
      exact TOField.not_lt_of_le hle hlt

theorem r27FirstHit_ofQ_cost (p : TreeN → Bool) (e : OmegaOrientedEdge TreeN.zero) :
    omegaRealEdgeCost (fun v => TreeR.ofQ (omegaFirstHitData p v)) e =
      TreeR.ofQ (omegaEdgeCost TreeN.zero (omegaFirstHitData p) e) :=
  omegaRealEdgeCost_ofQ (omegaFirstHitData p) e

theorem r27FirstHit_bounded (p : TreeN → Bool) :
    omegaBoundedEnergy TreeN.zero (omegaFirstHitData p) :=
  ⟨𝟙, omegaFirstHitData_energyBound p⟩

/-- Rationale Form der notwendigen Richtung. -/
theorem r27LPO_of_rationalTailTight
    (H : ∀ U : OmegaNode TreeN.zero → QStar, omegaBoundedEnergy TreeN.zero U →
      OmegaRealTailTight (fun v => TreeR.ofQ (U v))) :
    TreeR.LPO :=
  fun p => r27FirstHit_tailTight_decides p _ (r27FirstHit_ofQ_cost p)
    (H _ (r27FirstHit_bounded p))

/-- Reelle Funktionsform der notwendigen Richtung. -/
theorem r27LPO_of_realTailTight
    (H : ∀ U : OmegaNode TreeN.zero → TreeR QStar,
      OmegaRealBoundedEnergy U → OmegaRealTailTight U) :
    TreeR.LPO :=
  r27LPO_of_rationalTailTight
    (fun U hU => H _ (omegaRealBoundedEnergy_ofQ U hU))

/-- Trägerform zu beliebigem Anker. -/
theorem r27LPO_of_pinnedTailTight (a : OmegaNode TreeN.zero)
    (H : ∀ W : OmegaPinnedRealEnergyCarrier a, OmegaRealTailTight W.potential) :
    TreeR.LPO := by
  intro p
  let W := omegaPinnedRationalPotential a (omegaFirstHitData p) (r27FirstHit_bounded p)
  refine r27FirstHit_tailTight_decides p W.potential (fun e => ?_) (H W)
  have hs := omegaRealEdgeDrop_shift (fun v => TreeR.ofQ (omegaFirstHitData p v))
    (-TreeR.ofQ (omegaFirstHitData p a)) e
  change omegaRealEdgeDrop
      (fun v => TreeR.ofQ (omegaFirstHitData p v) + -TreeR.ofQ (omegaFirstHitData p a)) e *
    omegaRealEdgeDrop
      (fun v => TreeR.ofQ (omegaFirstHitData p v) + -TreeR.ofQ (omegaFirstHitData p a)) e = _
  rw [hs]
  exact r27FirstHit_ofQ_cost p e

/-- Exakte Äquivalenz für rationale Potentiale (mit G745). -/
theorem r27RationalTailTight_iff_LPO :
    (∀ U : OmegaNode TreeN.zero → QStar, omegaBoundedEnergy TreeN.zero U →
      OmegaRealTailTight (fun v => TreeR.ofQ (U v))) ↔ TreeR.LPO :=
  ⟨r27LPO_of_rationalTailTight, fun hl U hU => r27RationalTailTight_of_lpo hl U hU⟩

/-- Äquivalenz für reelle Potentiale unter `SequenceLifting` (mit G745). -/
theorem r27RealTailTight_iff_LPO_of_lifting (hs : TreeR.SequenceLifting QStar) :
    (∀ U : OmegaNode TreeN.zero → TreeR QStar,
      OmegaRealBoundedEnergy U → OmegaRealTailTight U) ↔ TreeR.LPO :=
  ⟨r27LPO_of_realTailTight, fun hl U hU => r27TailTight_of_lpo_lifting hl hs U hU⟩

end Rootless
end LocalStar
