import Rootless_Global.G757EnergyTailLogicalDecision

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! G758. A comparison bit trace may be normalized to a sign trace;
    the latter already implies the proposition-level LPO principle.
    No existential real representative is selected in these reductions. -/

def r34PositiveTraceChoice (K : Type) [TOField K] : Prop :=
  ∀ x : TreeN → TreeR K,
    ∃ b : TreeN → Bool,
      ∀ n, b n = true ↔ (𝟘 : TreeR K) < x n

theorem r34PositiveTrace_of_comparisonChoice {K : Type} [TOField K]
    (hc : r31ComparisonChoice K) : r34PositiveTraceChoice K := by
  intro x
  obtain ⟨b, hb⟩ := hc x (fun _ => (𝟘 : K))
  refine ⟨b, fun n => ?_⟩
  have h := hb n
  rw [TreeR.ofQ_zero] at h
  exact h

theorem r34ComparisonChoice_of_positiveTrace {K : Type} [TOField K]
    (hc : r34PositiveTraceChoice K) : r31ComparisonChoice K := by
  intro x p
  obtain ⟨b, hb⟩ := hc (fun n => x n + -TreeR.ofQ (p n))
  refine ⟨b, fun n => ?_⟩
  constructor
  · intro hbit
    have hpos := (hb n).mp hbit
    have h' : RPos (x n + -TreeR.ofQ (p n)) :=
      (TreeR.pos_iff _).1 hpos
    exact h'
  · intro hlt
    apply (hb n).mpr
    apply (TreeR.pos_iff _).2
    exact hlt

theorem r34PositiveTrace_iff_comparisonChoice {K : Type} [TOField K] :
    r34PositiveTraceChoice K ↔ r31ComparisonChoice K :=
  ⟨r34ComparisonChoice_of_positiveTrace,
   r34PositiveTrace_of_comparisonChoice⟩

theorem r34ZeroOrApart_of_positiveTrace {K : Type} [TOField K]
    (hc : r34PositiveTraceChoice K) : TreeR.ZeroOrApart K := by
  intro x
  obtain ⟨bp, hp⟩ := hc (fun _ => x)
  obtain ⟨bn, hn⟩ := hc (fun _ => -x)
  cases hbp : bp TreeN.zero with
  | true =>
    exact Or.inr (Or.inr ((hp TreeN.zero).mp hbp))
  | false =>
    cases hbn : bn TreeN.zero with
    | true =>
      apply Or.inr
      apply Or.inl
      have hneg : (𝟘 : TreeR K) < -x := (hn TreeN.zero).mp hbn
      have hpos : RPos (-x) := (TreeR.pos_iff (-x)).1 hneg
      show RPos ((𝟘 : TreeR K) + -x)
      rw [zero_add]
      exact hpos
    | false =>
      apply Or.inl
      apply TreeR.eq_of_not_apart
      intro ha
      cases ha with
      | inl hneg =>
        have hpos : RPos (-x) := by
          have h := hneg
          change RPos ((𝟘 : TreeR K) + -x) at h
          rw [zero_add] at h
          exact h
        have ht : bn TreeN.zero = true :=
          (hn TreeN.zero).mpr ((TreeR.pos_iff (-x)).2 hpos)
        rw [hbn] at ht
        cases ht
      | inr hpos =>
        have ht : bp TreeN.zero = true := (hp TreeN.zero).mpr hpos
        rw [hbp] at ht
        cases ht

theorem r34LPO_of_positiveTrace {K : Type} [TOField K]
    (hc : r34PositiveTraceChoice K) : TreeR.LPO :=
  TreeR.lpo_of_zeroOrApart (r34ZeroOrApart_of_positiveTrace hc)

theorem r34LPO_of_comparisonChoice {K : Type} [TOField K]
    (hc : r31ComparisonChoice K) : TreeR.LPO :=
  r34LPO_of_positiveTrace (r34PositiveTrace_of_comparisonChoice hc)

theorem r34ComparisonChoice_iff_LPO_of_uniqueBinary {K : Type} [TOField K]
    (hu : r29UniqueBinaryChoice) :
    r31ComparisonChoice K ↔ TreeR.LPO :=
  ⟨r34LPO_of_comparisonChoice,
    fun hl => r31ComparisonChoice_of_lpo_uniqueBinary hl hu⟩

theorem r34RealTailTight_of_comparisonChoice
    (hc : r31ComparisonChoice QStar)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U) : OmegaRealTailTight U :=
  r27TailTight_of_lpo_lifting
    (r34LPO_of_comparisonChoice hc)
    (r31SequenceLifting_of_comparisonChoice hc) U hU

theorem r34SquareCauchy_of_comparisonChoice
    (hc : r31ComparisonChoice QStar) : r28SquareCauchyPrinciple :=
  r28RealTail_iff_squareCauchy.mp
    (fun U hU => r34RealTailTight_of_comparisonChoice hc U hU)

end Rootless
end LocalStar
