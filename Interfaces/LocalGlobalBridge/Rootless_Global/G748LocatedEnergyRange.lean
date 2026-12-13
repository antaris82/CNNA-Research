import Rootless_Global.G747UnrestrictedRealGradientIntegration

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def r28RangeGap (f : TreeN → TreeR QStar) : Prop :=
  ∀ a : TreeR QStar, ∀ k : TreeN,
    (∃ i, a < f i) ∨ (∀ n, f n ≤ a + TreeR.ofQ (eps k))

def r28NearRange (f : TreeN → TreeR QStar) : Prop :=
  ∀ k : TreeN, ∃ i : TreeN, ∀ n : TreeN, f n ≤ f i + TreeR.ofQ (eps k)

theorem r28RangeGap_of_near (f : TreeN → TreeR QStar) (h : r28NearRange f) : r28RangeGap f := by
  intro a k
  obtain ⟨i,hi⟩ := h (TreeN.succ k)
  have hpos := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) (TreeN.succ k))
  rw [TreeR.ofQ_zero] at hpos
  have hlt := TreeR.add_lt_add_right a hpos
  rw [zero_add, add_comm (TreeR.ofQ (eps (TreeN.succ k))) a] at hlt
  cases TreeR.lt_cotrans (f i) hlt with
  | inl h1 => exact Or.inl ⟨i,h1⟩
  | inr h1 =>
    apply Or.inr
    intro n
    have h2 := TreeR.le_trans (hi n) (TreeR.add_le_add_right (TreeR.ofQ (eps (TreeN.succ k))) (TreeR.le_of_lt h1))
    rw [add_assoc, ← TreeR.ofQ_add, eps_succ_add] at h2
    exact h2

private theorem r28RangeGrid (f : TreeN → TreeR QStar) (h : r28RangeGap f) (k : TreeN)
    (N : TreeN) (a : QStar)
    (hu : ∀ n, f n ≤ TreeR.ofQ (a + natCast N * eps (TreeN.succ k)))
    (ha : ∃ i, TreeR.ofQ a ≤ f i) : ∃ i, ∀ n, f n ≤ f i + TreeR.ofQ (eps k) := by
  induction N generalizing a with
  | nil =>
    obtain ⟨i,hi⟩ := ha
    refine ⟨i, fun n => ?_⟩
    have hb := hu n
    rw [natCast_nil, zero_mul, add_zero] at hb
    exact TreeR.le_trans (TreeR.le_trans hb hi) (TreeR.rclose_self (f i) (eps k) (eps_nonneg k)).1
  | cons c N ih =>
    cases h (TreeR.ofQ (a + eps (TreeN.succ k))) (TreeN.succ k) with
    | inl hhit =>
      obtain ⟨i,hi⟩ := hhit
      refine ih (a + eps (TreeN.succ k)) ?_ ⟨i, TreeR.le_of_lt hi⟩
      intro n
      have hb := hu n
      rw [natCast_cons, right_distrib, one_mul, ← add_assoc] at hb
      exact hb
    | inr hs =>
      obtain ⟨i,hi⟩ := ha
      refine ⟨i, fun n => ?_⟩
      have hn := hs n
      rw [← TreeR.ofQ_add, add_assoc, eps_succ_add, TreeR.ofQ_add] at hn
      exact TreeR.le_trans hn (TreeR.add_le_add_right (TreeR.ofQ (eps k)) hi)

theorem r28Near_of_rangeGap (f : TreeN → TreeR QStar) (M : TreeR QStar)
    (hu : ∀ n, f n ≤ M) (h : r28RangeGap f) : r28NearRange f := by
  intro k
  obtain ⟨B,hB⟩ := TreeR.archimedean_abs (f TreeN.zero)
  obtain ⟨A,hA⟩ := TreeR.archimedean M
  let a : QStar := -natCast B
  let d : QStar := eps (TreeN.succ k)
  let x := (natCast A + -a) * inv d
  let N := archBound x
  have hx : x ≤ natCast N := le_archBound x
  have hh := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (eps_pos (K := QStar) (TreeN.succ k))) hx
  change ((natCast A + -a) * inv d) * d ≤ natCast N * d at hh
  have hd : 𝟘 < d := eps_pos _
  rw [mul_assoc, inv_mul_cancel' (fun e => (TOField.ne_of_lt hd) e.symm), mul_one] at hh
  have hb := TOField.add_le_add_left a hh
  rw [add_comm (natCast A) (-a), ← add_assoc, add_neg_cancel, zero_add] at hb
  refine r28RangeGrid f h k N a (fun n => ?_) ⟨TreeN.zero, ?_⟩
  · exact TreeR.le_trans (hu n) (TreeR.le_trans (TreeR.le_of_lt hA) (TreeR.ofQ_le_ofQ hb))
  · change TreeR.ofQ (-natCast B) ≤ f TreeN.zero
    rw [TreeR.ofQ_neg]
    exact TreeR.le_of_lt hB.2

theorem r28RangeGap_iff_near_of_bounded (f : TreeN → TreeR QStar) (M : TreeR QStar)
    (hu : ∀ n, f n ≤ M) : r28RangeGap f ↔ r28NearRange f :=
  ⟨r28Near_of_rangeGap f M hu, r28RangeGap_of_near f⟩

theorem r28RangeGap_of_lpo_names (hl : TreeR.LPO) (f : TreeN → TreeR QStar)
    (names : TreeN → CSeq QStar) (hn : ∀ n, TreeR.mkR (names n) = f n)
    (M : TreeR QStar) (hu : ∀ n, f n ≤ M) : r28RangeGap f :=
  r28RangeGap_of_near f (r27NamedRealNear_of_lpo hl f names hn M hu)

theorem r28TailTight_iff_energyRangeGap (U : OmegaNode TreeN.zero → TreeR QStar)
    (hU : OmegaRealBoundedEnergy U) : OmegaRealTailTight U ↔
    r28RangeGap (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n)) := by
  obtain ⟨M,hM⟩ := hU
  exact (r27TailTight_iff_exhaustion_near U).trans
    (r28RangeGap_iff_near_of_bounded _ M (fun n => hM _ (omegaEdgeExhaustion_nodup n))).symm

theorem r28SquareCauchy_iff_rangeGap : r28SquareCauchyPrinciple ↔
    ∀ g : OmegaOrientedEdge TreeN.zero → TreeR QStar, r28SquareBound g →
      r28RangeGap (fun n => SComplex.sumRL (omegaEdgeExhaustion n) (fun e => g e * g e)) := by
  constructor
  · intro h g hg
    let U := r28GradientIntegral (OmegaNode.spine TreeZ.zeroZ) g
    have hU : OmegaRealBoundedEnergy U := (r28GradientIntegral_bounded_iff _ g).mpr hg
    have ht := (r28RealTail_iff_squareCauchy.mpr h) U hU
    have hG := (r28TailTight_iff_energyRangeGap U hU).mp ht
    have he : (fun n => omegaRealEnergyOn U (omegaEdgeExhaustion n)) =
        (fun n => SComplex.sumRL (omegaEdgeExhaustion n) (fun e => g e * g e)) :=
      funext (fun n => r28GradientIntegral_energyOn _ g (omegaEdgeExhaustion n))
    rw [he] at hG
    exact hG
  · intro h
    apply r28RealTail_iff_squareCauchy.mp
    intro U hU
    exact (r28TailTight_iff_energyRangeGap U hU).mpr (h (omegaRealEdgeDrop U) hU)

end Rootless
end LocalStar
