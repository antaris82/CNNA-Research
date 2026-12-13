import Rootless_Global.G744HaarCompletionRangePrinciples

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

private theorem r27GridNear (hl : TreeR.LPO) (q : TreeN → QStar) (d : QStar)
    (hd : 𝟘 < d) (N : TreeN) (a : QStar)
    (hu : ∀ n, q n ≤ a + natCast N * d) (ha : ∃ i, a ≤ q i) :
    ∃ i, ∀ n, q n ≤ q i + d := by
  induction N generalizing a with
  | nil =>
    obtain ⟨i, hi⟩ := ha
    refine ⟨i, fun n => ?_⟩
    have hb := hu n
    rw [natCast_nil, zero_mul, add_zero] at hb
    have hh := TOField.add_le_add_left (q i) (TOField.le_of_lt hd)
    rw [add_zero] at hh
    exact TOField.le_trans (TOField.le_trans hb hi) hh
  | cons c N ih =>
    cases hl (fun n => decide (a + d < q n)) with
    | inl h =>
      obtain ⟨i, hi⟩ := h
      have hi' : a + d < q i := of_decide_eq_true hi
      refine ih (a + d) ?_ ⟨i, TOField.le_of_lt hi'⟩
      intro n
      have hb := hu n
      rw [natCast_cons, right_distrib, one_mul, ← add_assoc] at hb
      exact hb
    | inr h =>
      obtain ⟨i, hi⟩ := ha
      refine ⟨i, fun n => ?_⟩
      have hn : q n ≤ a + d := TOField.le_of_not_lt (fun hlt => by
        have ht : decide (a + d < q n) = true := decide_eq_true hlt
        rw [h n] at ht
        contradiction)
      exact TOField.le_trans hn (TOField.add_le_add_right d hi)

theorem r27RationalNear_of_lpo (hl : TreeR.LPO) (q : TreeN → QStar) (M d : QStar)
    (hd : 𝟘 < d) (hu : ∀ n, q n ≤ M) : ∃ i, ∀ n, q n ≤ q i + d := by
  let a := q TreeN.zero
  let x := (M + -a) * inv d
  let N := archBound x
  have hx : x ≤ natCast N := le_archBound x
  have h := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt hd) hx
  change ((M + -a) * inv d) * d ≤ natCast N * d at h
  rw [mul_assoc, inv_mul_cancel' (fun e => (TOField.ne_of_lt hd) e.symm), mul_one] at h
  have hb := TOField.add_le_add_left a h
  rw [add_comm M (-a), ← add_assoc, add_neg_cancel, zero_add] at hb
  exact r27GridNear hl q d hd N a (fun n => TOField.le_trans (hu n) hb) ⟨TreeN.zero, TOField.le_refl _⟩

theorem r27NamedRealNear_of_lpo (hl : TreeR.LPO) (f : TreeN → TreeR QStar)
    (names : TreeN → CSeq QStar) (hn : ∀ n, TreeR.mkR (names n) = f n)
    (M : TreeR QStar) (hu : ∀ n, f n ≤ M) (k : TreeN) :
    ∃ i, ∀ n, f n ≤ f i + TreeR.ofQ (eps k) := by
  let j := TreeN.succ (TreeN.succ k)
  let q := fun n => TreeR.approxAt (names n) j
  obtain ⟨B, hB⟩ := TreeR.archimedean M
  have hc (n : TreeN) : TreeR.RClose (f n) (TreeR.ofQ (q n)) (eps j) := by
    have h := TreeR.approxAt_close (names n) j
    rw [hn n] at h
    exact h
  have hq (n : TreeN) : q n ≤ natCast B + eps j := by
    apply TreeR.le_of_ofQ_le
    rw [TreeR.ofQ_add]
    exact TreeR.le_trans (hc n).2 (TreeR.add_le_add_right (TreeR.ofQ (eps j)) (TreeR.le_trans (hu n) (TreeR.le_of_lt hB)))
  obtain ⟨i, hi⟩ := r27RationalNear_of_lpo hl q (natCast B + eps j) (eps (TreeN.succ k)) (eps_pos _) hq
  refine ⟨i, fun n => ?_⟩
  have hq' := TreeR.ofQ_le_ofQ (hi n)
  rw [TreeR.ofQ_add] at hq'
  have h1 := TreeR.le_trans (hc n).1 (TreeR.add_le_add_right (TreeR.ofQ (eps j)) hq')
  have h2 := TreeR.le_trans h1 (TreeR.add_le_add_right (TreeR.ofQ (eps j))
    (TreeR.add_le_add_right (TreeR.ofQ (eps (TreeN.succ k))) (hc i).2))
  have he : (eps (K := QStar) j + eps (TreeN.succ k)) + eps j = eps k := by
    rw [CSR.add_right_comm]
    change eps (K := QStar) (TreeN.succ (TreeN.succ k)) + eps (TreeN.succ (TreeN.succ k)) + eps (TreeN.succ k) = eps k
    exact eps_three k
  rw [add_assoc (f i) (TreeR.ofQ (eps j)) (TreeR.ofQ (eps (TreeN.succ k))),
    add_assoc (f i), ← TreeR.ofQ_add, ← TreeR.ofQ_add, he] at h2
  exact h2

theorem r27TailTight_of_lpo_names (hl : TreeR.LPO)
    (U : OmegaNode TreeN.zero → TreeR QStar) (hU : OmegaRealBoundedEnergy U)
    (hn : r26EdgeNaming (omegaRealEdgeDrop U)) : OmegaRealTailTight U := by
  obtain ⟨M, hM⟩ := hU
  obtain ⟨names, hs⟩ := hn
  let f := fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n)
  let ns := fun n => omegaRealNamedEnergySeq names (omegaEdgeExhaustion n)
  have hn' : ∀ n, TreeR.mkR (ns n) = f n := fun n =>
    omegaRealNamedEnergySeq_rep U names _ (fun e _ => hs e)
  intro k
  obtain ⟨i, hi⟩ := r27NamedRealNear_of_lpo hl f ns hn' M
    (fun n => hM _ (omegaEdgeExhaustion_nodup n)) k
  refine ⟨omegaEdgeExhaustion i, omegaEdgeExhaustion_nodup i, ?_⟩
  refine omegaRealExhaustion_tail_of_gap U _ (omegaEdgeExhaustion_nodup i) (f i + TreeR.ofQ (eps k)) (eps k) ?_ (TreeR.le_refl _)
  intro F hF
  obtain ⟨n, hFn⟩ := omegaEdgeExhaustion_finite_cover F
  exact TreeR.le_trans (omegaRealEnergyOn_cover_le U F _ hF (omegaEdgeExhaustion_nodup n) hFn) (hi n)

theorem r27TailTight_of_lpo_lifting (hl : TreeR.LPO) (hs : TreeR.SequenceLifting QStar)
    (U : OmegaNode TreeN.zero → TreeR QStar) (hU : OmegaRealBoundedEnergy U) : OmegaRealTailTight U :=
  r27TailTight_of_lpo_names hl U hU ((r26EdgeNaming_iff_sequenceLifting.mpr hs) (omegaRealEdgeDrop U))

theorem r27TailTight_iff_exhaustion_near (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaRealTailTight U ↔ ∀ k : TreeN, ∃ i : TreeN, ∀ n : TreeN,
      omegaRealEnergyOn U (omegaEdgeExhaustion n) ≤ omegaRealEnergyOn U (omegaEdgeExhaustion i) + TreeR.ofQ (eps k) := by
  constructor
  · intro ht k
    obtain ⟨i, hi⟩ := (r26TailTight_exhaustion U).mp ht k
    exact ⟨i, fun n => omegaRealEnergyOn_le_probe_add_exterior U _ _ (omegaEdgeExhaustion_nodup i) (omegaEdgeExhaustion_nodup n) (eps k) hi⟩
  · intro hn k
    obtain ⟨i, hi⟩ := hn k
    refine ⟨omegaEdgeExhaustion i, omegaEdgeExhaustion_nodup i, ?_⟩
    refine omegaRealExhaustion_tail_of_gap U _ (omegaEdgeExhaustion_nodup i)
      (omegaRealEnergyOn U (omegaEdgeExhaustion i) + TreeR.ofQ (eps k)) (eps k) ?_ (TreeR.le_refl _)
    intro F hF
    obtain ⟨n, hFn⟩ := omegaEdgeExhaustion_finite_cover F
    exact TreeR.le_trans (omegaRealEnergyOn_cover_le U F _ hF (omegaEdgeExhaustion_nodup n) hFn) (hi n)

theorem r27TailTight_iff_exhaustion_cauchy (U : OmegaNode TreeN.zero → TreeR QStar) :
    OmegaRealTailTight U ↔ TreeR.RCauchy (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n)) := by
  constructor
  · intro ht k
    obtain ⟨i, hi⟩ := (r27TailTight_iff_exhaustion_near U).mp ht k
    exact ⟨i, fun n m _ hm => TreeR.le_trans (hi n)
      (TreeR.add_le_add_right (TreeR.ofQ (eps k)) (omegaRealExhaustion_energy_mono U i m hm))⟩
  · intro hc
    apply (r27TailTight_iff_exhaustion_near U).mpr
    intro k
    obtain ⟨i, hi⟩ := hc k
    exact ⟨i, fun n => TreeR.le_trans (omegaRealExhaustion_energy_mono U n (TreeN.maxN i n) (TreeN.le_maxN_right i n))
      (hi (TreeN.maxN i n) i (TreeN.le_maxN_left i n) (TreeN.le_refl i))⟩

theorem r27HaarRepresentable_iff_tail_of_choice (hc : TreeR.ChoiceNN)
    (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) :
    r26HaarRepresentable p U ↔ OmegaRealTailTight U.potential :=
  r26HaarRepresentable_iff_tail_of_choice_lifting hc
    (Scalar.seqLifting_of_seqApprox (TreeR.seqApprox_of_choice hc)) p U

theorem r27BMC_of_lpo_choice (hl : TreeR.LPO) (hc : TreeR.ChoiceNN) : TreeR.BoundedMonotoneConvergence QStar := by
  intro f hm hbound
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨names, hn⟩ := (Scalar.seqLifting_of_seqApprox (TreeR.seqApprox_of_choice hc : TreeR.SequenceApprox QStar)) f
  apply TreeR.modulusFreeComplete_of_choice hc f
  intro k
  obtain ⟨i, hi⟩ := r27NamedRealNear_of_lpo hl f names hn M hM k
  exact ⟨i, fun n m _ hm' => TreeR.le_trans (hi n) (TreeR.add_le_add_right (TreeR.ofQ (eps k)) (hm i m hm'))⟩

theorem r27BMC_iff_lpo_of_choice (hc : TreeR.ChoiceNN) : TreeR.BoundedMonotoneConvergence QStar ↔ TreeR.LPO :=
  ⟨TreeR.lpo_of_bmc, fun hl => r27BMC_of_lpo_choice hl hc⟩

theorem r27RationalTailTight_of_lpo (hl : TreeR.LPO)
    (U : OmegaNode TreeN.zero → QStar) (hU : omegaBoundedEnergy TreeN.zero U) :
    OmegaRealTailTight (fun v => TreeR.ofQ (U v)) := by
  apply r27TailTight_of_lpo_names hl _ (omegaRealBoundedEnergy_ofQ U hU)
  refine ⟨fun e => constSeq (omegaEdgeDrop TreeN.zero U e), fun e => ?_⟩
  exact (omegaRealEdgeDrop_ofQ U e).symm

theorem r27TailTight_of_bmc (hb : TreeR.BoundedMonotoneConvergence QStar)
    (U : OmegaNode TreeN.zero → TreeR QStar) (hU : OmegaRealBoundedEnergy U) : OmegaRealTailTight U := by
  let f := fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n)
  obtain ⟨M, hM⟩ := hU
  have hm : TreeR.Monotone f := omegaRealExhaustion_energy_mono U
  obtain ⟨E, hE⟩ := hb f hm ⟨M, fun n => hM _ (omegaEdgeExhaustion_nodup n)⟩
  have hL := TreeR.lub_of_monotone_converges hm hE
  apply (r27TailTight_iff_exhaustion_near U).mpr
  intro k
  obtain ⟨i, hi⟩ := hE k
  exact ⟨i, fun n => TreeR.le_trans (hL.1 _ ⟨n, rfl⟩) (hi i (TreeN.le_refl i)).2⟩

theorem r27AllHaarRepresentable_of_lpo_choice (hl : TreeR.LPO) (hc : TreeR.ChoiceNN)
    (p : OmegaNode TreeN.zero) (U : OmegaPinnedRealEnergyCarrier p) : r26HaarRepresentable p U :=
  (r27HaarRepresentable_iff_tail_of_choice hc p U).mpr
    (r27TailTight_of_bmc (r27BMC_of_lpo_choice hl hc) U.potential U.finiteEnergy)

theorem r27TailTight_bounded (U : OmegaNode TreeN.zero → TreeR QStar)
    (ht : OmegaRealTailTight U) : OmegaRealBoundedEnergy U := by
  obtain ⟨i, hi⟩ := (r27TailTight_iff_exhaustion_near U).mp ht TreeN.zero
  refine ⟨omegaRealEnergyOn U (omegaEdgeExhaustion i) + TreeR.ofQ (eps TreeN.zero), fun F hF => ?_⟩
  obtain ⟨n, hFn⟩ := omegaEdgeExhaustion_finite_cover F
  exact TreeR.le_trans (omegaRealEnergyOn_cover_le U F _ hF (omegaEdgeExhaustion_nodup n) hFn) (hi n)

theorem r27RationalModulus_of_lpo_choice (hl : TreeR.LPO) (hc : TreeR.ChoiceNN) :
    OmegaRationalBoundedMonotoneHasModulus := by
  intro f hm hb
  obtain ⟨M, hM⟩ := hb
  apply TreeR.ratModulusSelection_of_choice hc f
  apply TreeR.isCauchy_of_rcauchy_ofQ
  intro k
  obtain ⟨i, hi⟩ := r27RationalNear_of_lpo hl f M (eps k) (eps_pos k) hM
  refine ⟨i, fun n m _ hm' => ?_⟩
  rw [← TreeR.ofQ_add]
  exact TreeR.ofQ_le_ofQ (TOField.le_trans (hi n) (TOField.add_le_add_right (eps k) (hm i m hm')))

theorem r27RationalModulus_iff_lpo_of_choice (hc : TreeR.ChoiceNN) :
    OmegaRationalBoundedMonotoneHasModulus ↔ TreeR.LPO :=
  ⟨omega_lpo_of_rational_bounded_monotone_modulus, fun hl => r27RationalModulus_of_lpo_choice hl hc⟩

theorem r27NestedBoundedResponseModulus_of_lpo_choice (hl : TreeR.LPO) (hc : TreeR.ChoiceNN) :
    OmegaNestedBoundedResponseModulus := by
  intro anchor terminals ha hnested g hg
  obtain ⟨M,hM⟩ := hg
  obtain ⟨hm,hb⟩ := omegaSolvedTerminalChain_energy_mono_and_bounded anchor terminals ha hnested g M hM
  exact (r27RationalModulus_of_lpo_choice hl hc) _ hm ⟨M,hb⟩

theorem r27NestedBoundedResponseModulus_iff_lpo_of_choice (hc : TreeR.ChoiceNN) :
    OmegaNestedBoundedResponseModulus ↔ TreeR.LPO :=
  ⟨fun h => omega_lpo_of_all_nested_bounded_response_moduli h (OmegaNode.spine TreeZ.zeroZ) TreeN.zero,
    fun hl => r27NestedBoundedResponseModulus_of_lpo_choice hl hc⟩

end Rootless
end LocalStar
