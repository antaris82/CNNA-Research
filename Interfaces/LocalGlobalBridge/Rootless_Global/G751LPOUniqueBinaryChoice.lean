import Rootless_Global.G750PerPrecisionRealRange
import LocalStar.ScalarApprox

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! # G751 — LPO und eindeutige binäre Auswahl liefern `SequenceLifting`

Die verbleibende Auswahlverpflichtung der reellen Restenergiefrage wird auf
**eindeutige Auswahl mit Werten in `Bool`** reduziert: jede `TreeN`-indizierte
Familie *entschiedener* Propositionen besitzt eine charakteristische Funktion.

Kette (alle Zwischenschritte außer dem ersten sind vorhandene Sätze):

* LPO liefert für jede reelle Zahl ohne Namen die exakte Vergleichsentscheidung
  `x < y ∨ ¬ x < y` auf Propositionsebene (`zeroOrApart_of_lpo`).
* Die charakteristische Funktion dieser Vergleiche ist eindeutig bestimmt; mit
  `r29UniqueBinaryChoice` existiert sie und liefert `Scalar.LocatedChoice K`.
* `Scalar.seqApprox_of_locatedChoice` und `Scalar.seqLifting_of_seqApprox`
  ergeben `SequenceApprox K` und `SequenceLifting K`.

`r29UniqueBinaryChoice` ist eine ausdrückliche, **nicht kanonische** Voraussetzung.
Sie folgt aus `Scalar.BinaryChoice` und damit aus `ChoiceNN`; ihre Ableitbarkeit
aus LPO und der Zahlengrundlage ist **offen**. -/

/-- Eindeutige binäre Auswahl: jede `TreeN`-indizierte Familie entschiedener
    Propositionen besitzt eine (notwendig eindeutige) charakteristische Funktion. -/
def r29UniqueBinaryChoice : Prop :=
  ∀ P : TreeN → Prop, (∀ n, P n ∨ ¬ P n) →
    ∃ b : TreeN → Bool, ∀ n, b n = true ↔ P n

/-- Die charakteristische Funktion ist eindeutig. -/
theorem r29UniqueBinaryChoice_unique (P : TreeN → Prop) (b c : TreeN → Bool)
    (hb : ∀ n, b n = true ↔ P n) (hc : ∀ n, c n = true ↔ P n) : b = c := by
  funext n
  cases hbn : b n with
  | true =>
    have := (hc n).mpr ((hb n).mp hbn)
    rw [this]
  | false =>
    cases hcn : c n with
    | false => rfl
    | true =>
      have := (hb n).mpr ((hc n).mp hcn)
      rw [hbn] at this
      exact nomatch this

/-- `BinaryChoice` (und damit `ChoiceNN`) impliziert eindeutige binäre Auswahl. -/
theorem r29UniqueBinaryChoice_of_binaryChoice (h : Scalar.BinaryChoice) :
    r29UniqueBinaryChoice := by
  intro P hP
  obtain ⟨b, hb⟩ := h P (fun n => ¬ P n) hP
  refine ⟨b, fun n => ⟨(hb n).1, fun hp => ?_⟩⟩
  cases hbn : b n with
  | true => rfl
  | false => exact absurd hp ((hb n).2 hbn)

theorem r29UniqueBinaryChoice_of_choiceNN (h : TreeR.ChoiceNN) : r29UniqueBinaryChoice :=
  r29UniqueBinaryChoice_of_binaryChoice (Scalar.binaryChoice_of_choiceNN h)

/-- Unter LPO ist der exakte reelle Vergleich auf Propositionsebene entschieden
    (ohne Cauchy-Namen). -/
theorem r29lt_decided_of_lpo {K : Type} [TOField K] (hl : TreeR.LPO) (x y : TreeR K) :
    x < y ∨ ¬ x < y := by
  cases TreeR.zeroOrApart_of_lpo (K := K) hl (y + -x) with
  | inl hz =>
    refine Or.inr (fun hxy => ?_)
    have hp : RPos (y + -x) := hxy
    rw [hz] at hp
    exact TreeR.lt_irrefl _ ((TreeR.pos_iff _).2 hp)
  | inr ha =>
    cases ha with
    | inl hneg =>
      refine Or.inr (fun hxy => ?_)
      have hpos : (𝟘 : TreeR K) < y + -x := (TreeR.pos_iff _).2 hxy
      exact TreeR.lt_irrefl _ (TreeR.lt_trans hpos hneg)
    | inr hpos =>
      exact Or.inl ((TreeR.pos_iff _).1 hpos)

/-- **Hauptschritt**: LPO und eindeutige binäre Auswahl liefern `LocatedChoice`. -/
theorem r29LocatedChoice_of_lpo_uniqueBinary {K : Type} [TOField K]
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) : Scalar.LocatedChoice K := by
  intro x p r hpr
  obtain ⟨b, hb⟩ := hu (fun n => TreeR.ofQ (p n) < x n)
    (fun n => r29lt_decided_of_lpo hl (TreeR.ofQ (p n)) (x n))
  refine ⟨b, fun n => ⟨(hb n).1, fun hf => ?_⟩⟩
  have hnot : ¬ TreeR.ofQ (p n) < x n := by
    intro h
    rw [(hb n).2 h] at hf
    exact nomatch hf
  exact TreeR.lt_of_le_of_lt (TreeR.le_of_not_lt hnot) (TreeR.ofQ_lt_ofQ (hpr n))

theorem r29SequenceApprox_of_lpo_uniqueBinary {K : Type} [TOField K]
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) : TreeR.SequenceApprox K :=
  Scalar.seqApprox_of_locatedChoice (r29LocatedChoice_of_lpo_uniqueBinary hl hu)

/-- **LPO ∧ eindeutige binäre Auswahl ⇒ `SequenceLifting`.** -/
theorem r29SequenceLifting_of_lpo_uniqueBinary {K : Type} [TOField K]
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) : TreeR.SequenceLifting K :=
  Scalar.seqLifting_of_seqApprox (r29SequenceApprox_of_lpo_uniqueBinary hl hu)

/-- **LPO ∧ eindeutige binäre Auswahl ⇒ universelle reelle Schwanzdichtheit.** -/
theorem r29RealTailTight_of_lpo_uniqueBinary (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar) (hU : OmegaRealBoundedEnergy U) :
    OmegaRealTailTight U :=
  r27TailTight_of_lpo_lifting hl (r29SequenceLifting_of_lpo_uniqueBinary hl hu) U hU

/-- Unter eindeutiger binärer Auswahl ist die universelle reelle
    Restenergiebedingung genau LPO. -/
theorem r29RealTailTight_iff_LPO_of_uniqueBinary (hu : r29UniqueBinaryChoice) :
    (∀ U : OmegaNode TreeN.zero → TreeR QStar,
      OmegaRealBoundedEnergy U → OmegaRealTailTight U) ↔ TreeR.LPO :=
  ⟨r27LPO_of_realTailTight, fun hl => r29RealTailTight_of_lpo_uniqueBinary hl hu⟩

/-- Ebenso für die quadratische Cauchy-Bedingung aus G747. -/
theorem r29SquareCauchy_iff_LPO_of_uniqueBinary (hu : r29UniqueBinaryChoice) :
    r28SquareCauchyPrinciple ↔ TreeR.LPO :=
  r28RealTail_iff_squareCauchy.symm.trans (r29RealTailTight_iff_LPO_of_uniqueBinary hu)

end Rootless
end LocalStar
