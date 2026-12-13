import Rootless_Global.G749PinnedGradientGaugeEquivalence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def r29PerPrecisionApprox (f : TreeN → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ q : TreeN → QStar,
    ∀ n, TreeR.RClose (f n) (TreeR.ofQ (q n))
      (eps (TreeN.succ (TreeN.succ k)))

theorem r29PerPrecisionApprox_of_names (f : TreeN → TreeR QStar)
    (names : TreeN → CSeq QStar)
    (hn : ∀ n, TreeR.mkR (names n) = f n) : r29PerPrecisionApprox f := by
  intro k
  refine ⟨(fun n => TreeR.approxAt (names n) (TreeN.succ (TreeN.succ k))), fun n => ?_⟩
  have h := TreeR.approxAt_close (names n) (TreeN.succ (TreeN.succ k))
  rw [hn n] at h
  exact h

theorem r29PerPrecisionApprox_of_lifting
    (hs : TreeR.SequenceLifting QStar) (f : TreeN → TreeR QStar) :
    r29PerPrecisionApprox f := by
  obtain ⟨names,hn⟩ := hs f
  exact r29PerPrecisionApprox_of_names f names hn

theorem r29Near_of_lpo_perPrecision (hl : TreeR.LPO) (f : TreeN → TreeR QStar)
    (M : TreeR QStar) (hu : ∀ n, f n ≤ M)
    (hp : r29PerPrecisionApprox f) : r28NearRange f := by
  intro k
  let j := TreeN.succ (TreeN.succ k)
  obtain ⟨q,hc⟩ := hp k
  obtain ⟨B,hB⟩ := TreeR.archimedean M
  have hq (n : TreeN) : q n ≤ natCast B + eps j := by
    apply TreeR.le_of_ofQ_le
    rw [TreeR.ofQ_add]
    exact TreeR.le_trans (hc n).2 (TreeR.add_le_add_right
      (TreeR.ofQ (eps j)) (TreeR.le_trans (hu n) (TreeR.le_of_lt hB)))
  obtain ⟨i, hi⟩ := r27RationalNear_of_lpo hl q (natCast B + eps j)
    (eps (TreeN.succ k)) (eps_pos _) hq
  refine ⟨i, fun n => ?_⟩
  have hq' := TreeR.ofQ_le_ofQ (hi n)
  rw [TreeR.ofQ_add] at hq'
  have h1 := TreeR.le_trans (hc n).1
    (TreeR.add_le_add_right (TreeR.ofQ (eps j)) hq')
  have h2 := TreeR.le_trans h1 (TreeR.add_le_add_right (TreeR.ofQ (eps j))
    (TreeR.add_le_add_right (TreeR.ofQ (eps (TreeN.succ k))) (hc i).2))
  have he : (eps (K := QStar) j + eps (TreeN.succ k)) + eps j = eps k := by
    rw [CSR.add_right_comm]
    change eps (K := QStar) (TreeN.succ (TreeN.succ k)) +
      eps (TreeN.succ (TreeN.succ k)) + eps (TreeN.succ k) = eps k
    exact eps_three k
  rw [add_assoc (f i) (TreeR.ofQ (eps j)) (TreeR.ofQ (eps (TreeN.succ k))),
    add_assoc (f i), ← TreeR.ofQ_add, ← TreeR.ofQ_add, he] at h2
  exact h2

theorem r29RangeGap_of_lpo_perPrecision (hl : TreeR.LPO)
    (f : TreeN → TreeR QStar) (M : TreeR QStar)
    (hu : ∀ n, f n ≤ M) (hp : r29PerPrecisionApprox f) :
    r28RangeGap f :=
  r28RangeGap_of_near f (r29Near_of_lpo_perPrecision hl f M hu hp)

theorem r29TailTight_of_lpo_energyProfile (hl : TreeR.LPO)
    (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U)
    (hp : r29PerPrecisionApprox
      (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n))) :
    OmegaRealTailTight U := by
  obtain ⟨M,hM⟩ := id hU
  apply (r28TailTight_iff_energyRangeGap U hU).mpr
  exact r29RangeGap_of_lpo_perPrecision hl _ M
    (fun n => hM _ (omegaEdgeExhaustion_nodup n)) hp

theorem r29SquareCauchy_of_lpo_profiles (hl : TreeR.LPO)
    (hp : ∀ g : OmegaOrientedEdge TreeN.zero → TreeR QStar,
      r28SquareBound g →
      r29PerPrecisionApprox
        (fun n => SComplex.sumRL (omegaEdgeExhaustion n) (fun e => g e * g e))) :
    r28SquareCauchyPrinciple := by
  apply (r28SquareCauchy_iff_rangeGap).mpr
  intro g hg
  obtain ⟨M,hM⟩ := id hg
  exact r29RangeGap_of_lpo_perPrecision hl _ M
    (fun n => hM _ (omegaEdgeExhaustion_nodup n)) (hp g hg)

def r29ApproxThresholdTests (f : TreeN → TreeR QStar) : Prop :=
  ∀ (a : TreeR QStar) (k : TreeN), ∃ t : TreeN → Bool,
    (∀ n, t n = true → a < f n) ∧
    (∀ n, t n = false → f n ≤ a + TreeR.ofQ (eps k))

theorem r29RangeGap_of_lpo_tests (hl : TreeR.LPO)
    (f : TreeN → TreeR QStar) (ht : r29ApproxThresholdTests f) :
    r28RangeGap f := by
  intro a k
  obtain ⟨t,hh,hn⟩ := ht a k
  cases hl t with
  | inl hit =>
    obtain ⟨i,hi⟩ := hit
    exact Or.inl ⟨i,hh i hi⟩
  | inr none =>
    exact Or.inr (fun n => hn n (none n))

end Rootless
end LocalStar
