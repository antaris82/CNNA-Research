import Rootless_Global.G756FiniteArithChoiceStrength
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar
namespace Rootless
theorem r33NearRange_decided (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice) (f : TreeN → TreeR QStar) :
    r28NearRange f ∨ ¬ r28NearRange f := by
  exact r33Pi3_decided hl hu
    (fun _ k i n => f n ≤ f i + TreeR.ofQ (eps k))
    (fun _ k i n => r31RealLe_decided_of_lpo hl _ _)
    TreeN.zero
theorem r33TailTight_decided (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaRealTailTight U ∨ ¬ OmegaRealTailTight U := by
  cases r33NearRange_decided hl hu
      (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n)) with
  | inl h => exact Or.inl ((r27TailTight_iff_exhaustion_near U).mpr h)
  | inr h =>
    exact Or.inr (fun ht => h ((r27TailTight_iff_exhaustion_near U).mp ht))
theorem r33TailTight_stable (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hnn : ¬ ¬ OmegaRealTailTight U) : OmegaRealTailTight U := by
  cases r33TailTight_decided hl hu U with
  | inl h => exact h
  | inr h => exact False.elim (hnn h)
theorem r33NotForall_witness (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (P : TreeN → Prop)
    (hd : ∀ n, P n ∨ ¬ P n)
    (hn : ¬ (∀ n, P n)) : ∃ n, ¬ P n := by
  have hdecNeg (n : TreeN) : (¬ P n) ∨ ¬ (¬ P n) := by
    cases hd n with
    | inl hp => exact Or.inr (fun h => h hp)
    | inr hp => exact Or.inl hp
  cases r31ExistsOrNone_of_lpo_uniqueBinary hl hu
      (fun n => ¬ P n) hdecNeg with
  | inl h => exact h
  | inr h =>
    have hall : ∀ n, P n := by
      intro n
      cases hd n with
      | inl hp => exact hp
      | inr hp => exact False.elim (h n hp)
    exact False.elim (hn hall)
theorem r33NotNearRange_counterprecision (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (f : TreeN → TreeR QStar)
    (hn : ¬ r28NearRange f) :
    ∃ k : TreeN, ∀ i : TreeN, ∃ n : TreeN,
      ¬ (f n ≤ f i + TreeR.ofQ (eps k)) := by
  have hdecK (k : TreeN) :
      (∃ i, ∀ n, f n ≤ f i + TreeR.ofQ (eps k)) ∨
      ¬ (∃ i, ∀ n, f n ≤ f i + TreeR.ofQ (eps k)) :=
    r33Sigma2_decided hl hu
      (fun _ i n => f n ≤ f i + TreeR.ofQ (eps k))
      (fun _ i n => r31RealLe_decided_of_lpo hl _ _) TreeN.zero
  obtain ⟨k,hk⟩ := r33NotForall_witness hl hu
    (fun k => ∃ i, ∀ n, f n ≤ f i + TreeR.ofQ (eps k)) hdecK hn
  refine ⟨k,fun i => ?_⟩
  have hno : ¬ (∀ n, f n ≤ f i + TreeR.ofQ (eps k)) :=
    fun hall => hk ⟨i,hall⟩
  have hdecN (n : TreeN) :
      (f n ≤ f i + TreeR.ofQ (eps k)) ∨
      ¬ (f n ≤ f i + TreeR.ofQ (eps k)) :=
    r31RealLe_decided_of_lpo hl _ _
  exact r33NotForall_witness hl hu
    (fun n => f n ≤ f i + TreeR.ofQ (eps k)) hdecN hno
theorem r33NotTailTight_counterprecision (hl : TreeR.LPO)
    (hu : r29UniqueBinaryChoice)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hn : ¬ OmegaRealTailTight U) :
    ∃ k : TreeN, ∀ i : TreeN, ∃ n : TreeN,
      ¬ (omegaRealEnergyOn U (omegaEdgeExhaustion n) ≤
        omegaRealEnergyOn U (omegaEdgeExhaustion i) + TreeR.ofQ (eps k)) := by
  apply r33NotNearRange_counterprecision hl hu
    (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n))
  intro hnear
  exact hn ((r27TailTight_iff_exhaustion_near U).mpr hnear)
end Rootless
end LocalStar
