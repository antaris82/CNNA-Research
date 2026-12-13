import Rootless_Global.G752DecidableWitnessSelection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! G753 — Spezifische Vergleichsauswahl, reelle Energiemoduli
     und Haar-Repräsentierbarkeit ohne ChoiceNN unter LPO +
     eindeutiger binärer Auswahl. -/

/-- Nur die wirklich benötigten Vergleiche: jede gegebene Folge von
    TreeR-Werten und rationalen Schwellen besitzt eine exakte Bool-Spur. -/
def r31ComparisonChoice (K : Type) [TOField K] : Prop :=
  ∀ (x : TreeN → TreeR K) (p : TreeN → K),
    ∃ b : TreeN → Bool, ∀ n, b n = true ↔ TreeR.ofQ (p n) < x n

/-- Die spezielle Vergleichsauswahl ist eine Konsequenz des allgemeinen
    Bool-Prinzips unter LPO; die Umkehrung bleibt offen. -/
theorem r31ComparisonChoice_of_lpo_uniqueBinary {K : Type} [TOField K]
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice) :
    r31ComparisonChoice K := by
  intro x p
  exact hu (fun n => TreeR.ofQ (p n) < x n)
    (fun n => r29lt_decided_of_lpo hl _ _)

/-- Eine solche exakte Bool-Spur liefert die weichere lokale LocatedChoice
    auch ohne LPO; hier gibt es keinen zusätzlichen Auswahl-Schritt. -/
theorem r31LocatedChoice_of_comparisonChoice {K : Type} [TOField K]
    (hc : r31ComparisonChoice K) : Scalar.LocatedChoice K := by
  intro x p r hpr
  obtain ⟨b,hb⟩ := hc x p
  refine ⟨b,fun n => ⟨(hb n).1,fun hf => ?_⟩⟩
  have hnot : ¬ TreeR.ofQ (p n) < x n := by
    intro h
    rw [(hb n).2 h] at hf
    exact nomatch hf
  exact TreeR.lt_of_le_of_lt (TreeR.le_of_not_lt hnot)
    (TreeR.ofQ_lt_ofQ (hpr n))

/-- Konsequenz des speziellen Vergleichsprinzips: simultane Cauchy-Namen.
    Dies zeigt, warum die spezielle Aufgabe nicht offensichtlich leicht ist. -/
theorem r31SequenceLifting_of_comparisonChoice {K : Type} [TOField K]
    (hc : r31ComparisonChoice K) : TreeR.SequenceLifting K :=
  Scalar.seqLifting_of_seqApprox
    (Scalar.seqApprox_of_locatedChoice (r31LocatedChoice_of_comparisonChoice hc))

/-- Pi_1-Auswahl macht aus der bloßen Existenz eines nahezu maximalen
    Energiefolgenindex einen gleichzeitig für alle Genauigkeiten gültigen Modulus. -/
theorem r31NearRange_modulus_of_lpo_uniqueBinary (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice) (f : TreeN → TreeR QStar)
    (h : r28NearRange f) :
    ∃ mu : TreeN → TreeN, ∀ k n,
      f n ≤ f (mu k) + TreeR.ofQ (eps k) := by
  exact r31Pi1CountableChoice hl hu
    (fun k i n => f n ≤ f i + TreeR.ofQ (eps k))
    (fun k i n => r31RealLe_decided_of_lpo hl _ _)
    h

/-- Unter LPO und eindeutiger Bool-Auswahl besitzt jedes beschränkt-
    energetische reelle Potential eine ganze Folge zertifizierter Cuts.
    ChoiceNN wird nicht verwendet. -/
theorem r31TailCutModulus_of_lpo_uniqueBinary
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U) :
    ∃ mu : TreeN → TreeN, ∀ k,
      OmegaRealPrimitiveExteriorBound U (omegaEdgeExhaustion (mu k)) (eps k) := by
  let e : TreeN → TreeR QStar := fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n)
  have ht : OmegaRealTailTight U := r29RealTailTight_of_lpo_uniqueBinary hl hu U hU
  obtain ⟨mu,hmu⟩ := r31NearRange_modulus_of_lpo_uniqueBinary hl hu e
    ((r27TailTight_iff_exhaustion_near U).mp ht)
  refine ⟨mu,fun k => ?_⟩
  refine omegaRealExhaustion_tail_of_gap U
    (omegaEdgeExhaustion (mu k)) (omegaEdgeExhaustion_nodup (mu k))
    (e (mu k) + TreeR.ofQ (eps k)) (eps k) ?_ (TreeR.le_refl _) 
  intro F hF
  obtain ⟨n,hn⟩ := omegaEdgeExhaustion_finite_cover F
  exact TreeR.le_trans
    (omegaRealEnergyOn_cover_le U F (omegaEdgeExhaustion n)
      hF (omegaEdgeExhaustion_nodup n) hn)
    (hmu k n)

/-- Hauptschluss: Alle gepinnten Potentiale beschränkter Energie besitzen
    unter LPO + UniqueBinaryChoice die tatsächliche Haar-Repräsentation;
    ChoiceNN ist hierfür nicht nötig. -/
theorem r31HaarRepresentable_of_lpo_uniqueBinary
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    r26HaarRepresentable p U := by
  obtain ⟨mu,hmu⟩ := r31TailCutModulus_of_lpo_uniqueBinary hl hu
    U.potential U.finiteEnergy
  obtain ⟨names,hn⟩ :=
    (r26EdgeNaming_iff_sequenceLifting.mpr
      (r29SequenceLifting_of_lpo_uniqueBinary hl hu))
      (omegaRealEdgeDrop U.potential)
  apply (omegaHaarNamedEnergyCompletion_range p U).mpr
  refine ⟨{ cuts := fun k => omegaEdgeExhaustion (mu (TreeN.succ (k+k)))
            nodup := fun k => omegaEdgeExhaustion_nodup _
            tail := fun k => hmu (TreeN.succ (k+k))
            anchorName := constSeq 𝟘
            anchorValue := by
              change TreeR.ofQ (𝟘 : QStar) = U.potential p
              rw [TreeR.ofQ_zero,U.gauge]
            edgeNames := fun _ => names
            edgeValues := fun _ e _ => hn e }⟩

/-- Die bisher von ChoiceNN abhängige SupData-Existenz wird durch die
    schwächere konkret analysierte Voraussetzung ersetzt. -/
theorem r31EnergySupData_of_lpo_uniqueBinary
    (hl : TreeR.LPO) (hu : r29UniqueBinaryChoice)
    (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    Nonempty (TreeR.SupData (OmegaRealSampleEnergySet U.potential)) :=
  ((r26HaarRepresentable_iff_names_sup p U).mp
    (r31HaarRepresentable_of_lpo_uniqueBinary hl hu p U)).2

/-- Der von ChoiceNN abhängige Satz über beschränkt monotone reelle Folgen
    kann durch LPO + UniqueBinaryChoice ersetzt werden. -/
theorem r31BMC_of_lpo_uniqueBinary (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice) : TreeR.BoundedMonotoneConvergence QStar := by
  intro f hm hbound
  obtain ⟨M,hM⟩ := hbound
  obtain ⟨names,hn⟩ := (r29SequenceLifting_of_lpo_uniqueBinary hl hu) f
  have hc : TreeR.RCauchy f := by
    intro k
    obtain ⟨i,hi⟩ := r27NamedRealNear_of_lpo hl f names hn M hM k
    refine ⟨i,fun n m _ hm' => ?_⟩
    exact TreeR.le_trans (hi n)
      (TreeR.add_le_add_right (TreeR.ofQ (eps k)) (hm i m hm'))
  exact (r31ModulusFreeComplete_of_lpo_uniqueBinary hl hu) f hc

/-- Unter der ausdrücklichen Prämisse UniqueBinaryChoice hat die volle
    monotone Vervollständigung dieselbe Stärke wie LPO. -/
theorem r31BMC_iff_lpo_of_uniqueBinary (hu : r29UniqueBinaryChoice) :
    TreeR.BoundedMonotoneConvergence QStar ↔ TreeR.LPO :=
  ⟨TreeR.lpo_of_bmc,fun hl => r31BMC_of_lpo_uniqueBinary hl hu⟩

end Rootless
end LocalStar
