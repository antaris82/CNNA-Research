import Rootless_Global.G759TailCounterprecision

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! # G760 — Zerlegung der Vergleichsauswahl in einen arithmetischen und einen Quotiententeil

`r35SigmaOneComprehension` ist ein rein zahlentheoretisches Prinzip über
Bool-Funktionen (keine reellen Zahlen, keine Quotienten): jede doppelt indizierte
Bool-Folge besitzt eine charakteristische Funktion ihrer Σ₁-Projektion.

Hauptergebnis:
`r34PositiveTraceChoice K ↔ r35SigmaOneComprehension ∧ SequenceLifting K`,
also ebenso für `r31ComparisonChoice K`.

Die offene Frage `LPO ⇒ ComparisonChoice` zerfällt damit in
(a) `LPO ⇒ r35SigmaOneComprehension` (arithmetisch) und
(b) `LPO ⇒ SequenceLifting K` (Quotientenstruktur von `TreeR`).
Beide bleiben **offen**. -/

/-- Σ₁-Komprehension für Bool-Folgen. -/
def r35SigmaOneComprehension : Prop :=
  ∀ t : TreeN → TreeN → Bool, ∃ b : TreeN → Bool, ∀ n, b n = true ↔ ∃ k, t n k = true

/-- Σ₁-Komprehension impliziert LPO (konstante äußere Familie). -/
theorem r35LPO_of_sigmaOneComprehension (h : r35SigmaOneComprehension) : TreeR.LPO := by
  intro p
  obtain ⟨b, hb⟩ := h (fun _ k => p k)
  cases hb0 : b TreeN.zero with
  | true => exact Or.inl ((hb TreeN.zero).1 hb0)
  | false =>
    refine Or.inr (fun n => TreeR.bool_false_of_ne_true (fun hp => ?_))
    have := (hb TreeN.zero).2 ⟨n, hp⟩
    rw [hb0] at this
    exact nomatch this

/-- LPO und eindeutige binäre Auswahl liefern Σ₁-Komprehension. -/
theorem r35SigmaOneComprehension_of_lpo_uniqueBinary (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice) : r35SigmaOneComprehension := by
  intro t
  refine hu (fun n => ∃ k, t n k = true) (fun n => ?_)
  cases hl (t n) with
  | inl h => exact Or.inl h
  | inr h =>
    refine Or.inr (fun ⟨k, hk⟩ => ?_)
    rw [h k] at hk
    exact nomatch hk

/-- Die Markov-Zahl einer Bool-Folge ist nicht negativ. -/
theorem r35markovReal_not_neg {K : Type} [TOField K] (p : TreeN → Bool) :
    ¬ markovReal K p < 𝟘 := by
  intro hneg
  have h1 : RPos (𝟘 + -markovReal K p) := hneg
  rw [zero_add] at h1
  obtain ⟨k, N, hN⟩ := seqPos_of_rpos
    (c := negSeq ⟨markovSeq p, fun k => k, markovSeq_isMod p⟩) h1
  have h2 : eps k ≤ -markovSeq (K := K) p N := hN N (TreeN.le_refl N)
  have h3 := TOField.neg_le_neg (markovSeq_nonneg (K := K) p N)
  rw [neg_zero] at h3
  exact TOField.lt_irrefl _
    (TOField.lt_of_lt_of_le (eps_pos (K := K) k) (TOField.le_trans h2 h3))

/-- Unter LPO ist die Markov-Zahl genau dann positiv, wenn ein Treffer existiert. -/
theorem r35markovReal_pos_iff {K : Type} [TOField K] (hl : TreeR.LPO) (p : TreeN → Bool) :
    (𝟘 : TreeR K) < markovReal K p ↔ ∃ k, p k = true := by
  constructor
  · intro h
    exact exists_true_of_markovReal_apart (Or.inr h)
  · intro ⟨k, hk⟩
    cases TreeR.zeroOrApart_of_lpo (K := K) hl (markovReal K p) with
    | inl hz =>
      have := none_of_markovReal_eq_zero hz k
      rw [hk] at this
      exact nomatch this
    | inr ha =>
      cases ha with
      | inl hneg => exact absurd hneg (r35markovReal_not_neg p)
      | inr hpos => exact hpos

/-- Positive Spurauswahl liefert Σ₁-Komprehension. -/
theorem r35SigmaOneComprehension_of_positiveTrace {K : Type} [TOField K]
    (hc : r34PositiveTraceChoice K) : r35SigmaOneComprehension := by
  intro t
  have hl := r34LPO_of_positiveTrace hc
  obtain ⟨b, hb⟩ := hc (fun n => markovReal K (t n))
  exact ⟨b, fun n => (hb n).trans (r35markovReal_pos_iff hl (t n))⟩

/-- Positiver Lückentest für reguläre Folgen. -/
def r35posGap {K : Type} [TOField K] (s : TreeN → K) (k : TreeN) : Bool :=
  decide (eps k + eps k + eps k < s k)

/-- Für eine reguläre Folge ist Positivität unter LPO genau ein positiver Lückentreffer. -/
theorem r35pos_iff_posGap {K : Type} [TOField K] (hl : TreeR.LPO)
    {s : TreeN → K} (hs : IsRegular s) :
    (𝟘 : TreeR K) < mkR (CSeq.ofRegular s hs) ↔ ∃ k, r35posGap s k = true := by
  constructor
  · intro hpos
    cases hl (gapTest s) with
    | inr hno =>
      have hz := eq_zero_of_no_gap hs hno
      rw [hz] at hpos
      exact absurd hpos (TreeR.lt_irrefl _)
    | inl hyes =>
      obtain ⟨k, hk⟩ := hyes
      have hg : eps k + eps k + eps k < abs (s k) := of_decide_eq_true hk
      cases TOField.le_or_lt (𝟘 : K) (s k) with
      | inl hp =>
        rw [abs_of_zero_le hp] at hg
        exact ⟨k, decide_eq_true hg⟩
      | inr hn =>
        rw [abs_of_nonpos (nonneg_of_zero_le (by
          have := TOField.neg_le_neg (TOField.le_of_lt hn)
          rw [neg_zero] at this
          exact this))] at hg
        have hneg : mkR (CSeq.ofRegular s hs) < 𝟘 := by
          show RPos (𝟘 + -mkR (CSeq.ofRegular s hs))
          rw [zero_add]
          exact rpos_mk (c := negSeq (CSeq.ofRegular s hs))
            ⟨k, k, fun m hm => lower_of_gap (regular_neg hs) (TOField.le_of_lt hg) hm⟩
        exact absurd (TreeR.lt_trans hpos hneg) (TreeR.lt_irrefl _)
  · intro ⟨k, hk⟩
    have hg : eps k + eps k + eps k < s k := of_decide_eq_true hk
    exact (pos_iff _).2 (rpos_mk ⟨k, k, fun m hm => lower_of_gap hs (TOField.le_of_lt hg) hm⟩)

/-- Σ₁-Komprehension und `SequenceLifting` liefern positive Spurauswahl. -/
theorem r35PositiveTrace_of_sigmaOne_lifting {K : Type} [TOField K]
    (hs : r35SigmaOneComprehension) (hlift : TreeR.SequenceLifting K) :
    r34PositiveTraceChoice K := by
  intro x
  have hl := r35LPO_of_sigmaOneComprehension hs
  obtain ⟨g, hg⟩ := hlift x
  obtain ⟨b, hb⟩ := hs (fun n k => r35posGap (reg (g n)) k)
  refine ⟨b, fun n => ?_⟩
  have hx : mkR (CSeq.ofRegular (reg (g n)) (isRegular_reg (g n))) = x n :=
    (mkR_reg (g n)).trans (hg n)
  rw [hb n, ← hx]
  exact (r35pos_iff_posGap hl (isRegular_reg (g n))).symm

/-- **Zerlegung**: positive Spurauswahl ist genau Σ₁-Komprehension plus `SequenceLifting`. -/
theorem r35PositiveTrace_iff_sigmaOne_lifting {K : Type} [TOField K] :
    r34PositiveTraceChoice K ↔ r35SigmaOneComprehension ∧ TreeR.SequenceLifting K :=
  ⟨fun hc => ⟨r35SigmaOneComprehension_of_positiveTrace hc,
      r31SequenceLifting_of_comparisonChoice (r34ComparisonChoice_of_positiveTrace hc)⟩,
   fun h => r35PositiveTrace_of_sigmaOne_lifting h.1 h.2⟩

/-- **Zerlegung** für die Vergleichsauswahl. -/
theorem r35ComparisonChoice_iff_sigmaOne_lifting {K : Type} [TOField K] :
    r31ComparisonChoice K ↔ r35SigmaOneComprehension ∧ TreeR.SequenceLifting K :=
  r34PositiveTrace_iff_comparisonChoice.symm.trans r35PositiveTrace_iff_sigmaOne_lifting

/-- Universelle reelle Schwanzdichtheit aus den beiden Teilen. -/
theorem r35RealTailTight_of_sigmaOne_lifting (hs : r35SigmaOneComprehension)
    (hlift : TreeR.SequenceLifting QStar)
    (U : OmegaNode TreeN.zero → TreeR QStar) (hU : OmegaRealBoundedEnergy U) :
    OmegaRealTailTight U :=
  r27TailTight_of_lpo_lifting (r35LPO_of_sigmaOneComprehension hs) hlift U hU

end Rootless
end LocalStar
