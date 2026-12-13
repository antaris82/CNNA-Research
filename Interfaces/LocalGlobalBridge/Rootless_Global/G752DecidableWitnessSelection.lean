import Rootless_Global.G751LPOUniqueBinaryChoice

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! G752 — Deterministische Suche ersetzt allgemeine abzählbare Auswahl,
     sobald die zweistellige Relation punktweise auf Prop-Ebene entschieden ist.
     Das Prädikat r29UniqueBinaryChoice bleibt eine explizite Prämisse. -/

/-- Eine konstruktive Indexsektion der vorhandenen Paar-Enumeration. -/
def r31PairIndex (k n : TreeN) : TreeN :=
  omegaBooleanSearch_first
    (fun m => decide (Scalar.pairDec m = (k,n)))
    (by
      obtain ⟨m,hm⟩ := Scalar.pairDec_surj k n
      exact ⟨m, decide_eq_true hm⟩)

theorem r31PairDecode_index (k n : TreeN) :
    Scalar.pairDec (r31PairIndex k n) = (k,n) := by
  apply of_decide_eq_true
  exact omegaBooleanSearch_first_true (fun m => decide (Scalar.pairDec m = (k,n))) _

/-- Eindeutige Bool-Auswahl genügt für die Auswahl von TreeN-Zeugen,
    sofern jeder einzelne Relationstest auf Prop-Ebene entscheidbar ist. -/
theorem r31DecidedCountableChoice (hu : r29UniqueBinaryChoice)
    (P : TreeN → TreeN → Prop)
    (hd : ∀ k n, P k n ∨ ¬ P k n)
    (he : ∀ k, ∃ n, P k n) :
    ∃ f : TreeN → TreeN, ∀ k, P k (f k) := by
  obtain ⟨bits,hbits⟩ := hu
    (fun m => P (Scalar.pairDec m).1 (Scalar.pairDec m).2)
    (fun m => hd _ _)
  have hcode (k n : TreeN) : bits (r31PairIndex k n) = true ↔ P k n := by
    have h := hbits (r31PairIndex k n)
    rw [r31PairDecode_index k n] at h
    exact h
  let choice (k : TreeN) : TreeN :=
    omegaBooleanSearch_first (fun n => bits (r31PairIndex k n)) (by
      obtain ⟨n,hn⟩ := he k
      exact ⟨n,(hcode k n).2 hn⟩)
  refine ⟨choice, fun k => ?_⟩
  exact (hcode k (choice k)).1
    (omegaBooleanSearch_first_true (fun n => bits (r31PairIndex k n)) _)

/-- LPO + Bool-Charakteristiken entscheiden die Existenz eines Treffers
    in jeder punktweise entschiedenen Prop-Folge (nicht nur in Bool-Folgen). -/
theorem r31ExistsOrNone_of_lpo_uniqueBinary (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice) (P : TreeN → Prop)
    (hd : ∀ n, P n ∨ ¬ P n) :
    (∃ n, P n) ∨ (∀ n, ¬ P n) := by
  obtain ⟨b,hb⟩ := hu P hd
  cases hl b with
  | inl h =>
    obtain ⟨n,hn⟩ := h
    exact Or.inl ⟨n,(hb n).1 hn⟩
  | inr h =>
    apply Or.inr
    intro n hp
    have ht : b n = true := (hb n).2 hp
    rw [h n] at ht
    cases ht

/-- Die universelle Quantifizierung einer entschiedenen Prop-Folge ist
    unter denselben expliziten Prämissen entscheidbar, auf Prop-Ebene. -/
theorem r31ForallOrNot_of_lpo_uniqueBinary (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice) (P : TreeN → Prop)
    (hd : ∀ n, P n ∨ ¬ P n) :
    (∀ n, P n) ∨ ¬ (∀ n, P n) := by
  have hnot (n : TreeN) : (¬ P n) ∨ ¬ (¬ P n) := by
    cases hd n with
    | inl hp => exact Or.inr (fun hn => hn hp)
    | inr hn => exact Or.inl hn
  cases r31ExistsOrNone_of_lpo_uniqueBinary hl hu (fun n => ¬ P n) hnot with
  | inl h =>
    obtain ⟨n,hn⟩ := h
    exact Or.inr (fun hp => hn (hp n))
  | inr h =>
    apply Or.inl
    intro n
    cases hd n with
    | inl hp => exact hp
    | inr hn => exact False.elim ((h n) hn)

/-- Auswahl für Pi_1-Relationen ohne ChoiceNN: Der innere Allquantor
    wird nur mittels LPO + eindeutiger Bool-Auswahl entschieden. -/
theorem r31Pi1CountableChoice (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice) (P : TreeN → TreeN → TreeN → Prop)
    (hd : ∀ k n j, P k n j ∨ ¬ P k n j)
    (he : ∀ k, ∃ n, ∀ j, P k n j) :
    ∃ f : TreeN → TreeN, ∀ k j, P k (f k) j := by
  obtain ⟨f,hf⟩ := r31DecidedCountableChoice hu
    (fun k n => ∀ j, P k n j)
    (fun k n => r31ForallOrNot_of_lpo_uniqueBinary hl hu (P k n) (hd k n))
    he
  exact ⟨f,fun k j => hf k j⟩

/-- Ein reeller nichtstrikter Vergleich ist unter LPO individuell
    entscheidbar (der Beweis lebt nur in Prop). -/
theorem r31RealLe_decided_of_lpo {K : Type} [TOField K]
    (hl : TreeR.LPO) (x y : TreeR K) :
    x ≤ y ∨ ¬ x ≤ y := by
  cases r29lt_decided_of_lpo hl y x with
  | inl h => exact Or.inr (fun hle => TreeR.not_lt_of_le hle h)
  | inr h => exact Or.inl (TreeR.le_of_not_lt h)

/-- Unter LPO + eindeutiger binärer Auswahl besitzt jede reelle Cauchy-Folge
    mit bloßer Prop-Cauchy-Eigenschaft einen simultanen Modulus. -/
theorem r31RCauchy_modulus_of_lpo_uniqueBinary {K : Type} [TOField K]
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (f : TreeN → TreeR K) (hc : TreeR.RCauchy f) :
    ∃ mu : TreeN → TreeN, TreeR.RCauchyMod f mu := by
  let P (k N t : TreeN) : Prop :=
    TreeN.PathLE N (Scalar.pairDec t).1 →
    TreeN.PathLE N (Scalar.pairDec t).2 →
    f (Scalar.pairDec t).1 ≤
      f (Scalar.pairDec t).2 + TreeR.ofQ (eps k)
  have hd (k N t : TreeN) : P k N t ∨ ¬ P k N t := by
    by_cases h1 : TreeN.PathLE N (Scalar.pairDec t).1
    · by_cases h2 : TreeN.PathLE N (Scalar.pairDec t).2
      · cases r31RealLe_decided_of_lpo hl (f (Scalar.pairDec t).1)
          (f (Scalar.pairDec t).2 + TreeR.ofQ (eps k)) with
        | inl h => exact Or.inl (fun _ _ => h)
        | inr h => exact Or.inr (fun hh => h (hh h1 h2))
      · exact Or.inl (fun _ h => False.elim (h2 h))
    · exact Or.inl (fun h _ => False.elim (h1 h))
  have he (k : TreeN) : ∃ N, ∀ t, P k N t := by
    obtain ⟨N,hN⟩ := hc k
    exact ⟨N,fun t => hN (Scalar.pairDec t).1 (Scalar.pairDec t).2⟩
  obtain ⟨mu,hmu⟩ := r31Pi1CountableChoice hl hu P hd he
  refine ⟨mu,fun k i j hi hj => ?_⟩
  obtain ⟨t,ht⟩ := Scalar.pairDec_surj i j
  have h := hmu k t
  change (TreeN.PathLE (mu k) (Scalar.pairDec t).1 →
    TreeN.PathLE (mu k) (Scalar.pairDec t).2 →
    f (Scalar.pairDec t).1 ≤
      f (Scalar.pairDec t).2 + TreeR.ofQ (eps k)) at h
  rw [ht] at h
  exact h hi hj

/-- ChoiceNN kann für modulusfreie reelle Folgenvollständigkeit durch
    LPO + eindeutige Bool-Auswahl ersetzt werden. -/
theorem r31ModulusFreeComplete_of_lpo_uniqueBinary {K : Type} [TOField K]
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) :
    TreeR.ModulusFreeCompleteness K := by
  intro f hf
  obtain ⟨mu,hmu⟩ := r31RCauchy_modulus_of_lpo_uniqueBinary hl hu f hf
  exact TreeR.complete_of_lifting
    (r29SequenceLifting_of_lpo_uniqueBinary hl hu) f mu hmu

/-- Entsprechende direkte Verfeinerung der ModulusSelection-Schnittstelle. -/
theorem r31ModulusSelection_of_lpo_uniqueBinary {K : Type} [TOField K]
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) :
    TreeR.ModulusSelection K :=
  r31RCauchy_modulus_of_lpo_uniqueBinary hl hu

end Rootless
end LocalStar
