import Rootless_Global.G760SigmaOneComprehension

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless

theorem p3bn_named_pos_iff_gap {K : Type} [TOField K] {s : TreeN → K} (hs : IsRegular s) :
    (𝟘 : TreeR K) < mkR (CSeq.ofRegular s hs) ↔ ∃ k, r35posGap s k = true := by
  constructor
  · intro hp
    obtain ⟨k,N,hN⟩ := seqPos_of_rpos ((pos_iff _).1 hp)
    let j := TreeN.succ (TreeN.succ (TreeN.succ k))
    let n := TreeN.maxN N j
    have hj : TreeN.PathLE j n := TreeN.le_maxN_right _ _
    have he := eps_le_eps (K := K) hj
    have h3 := TOField.le_trans (TOField.add_le_add (TOField.add_le_add he he) he)
      (three_eps_le (K := K) (TreeN.succ k))
    have hn : eps k ≤ s n := hN n (TreeN.le_maxN_left _ _)
    exact ⟨n, decide_eq_true (TOField.lt_of_lt_of_le (TOField.lt_of_le_of_lt h3 (eps_succ_lt k)) hn)⟩
  · intro ⟨k,hk⟩
    have hg : eps k + eps k + eps k < s k := of_decide_eq_true hk
    exact (pos_iff _).2 (rpos_mk ⟨k,k,fun m hm => lower_of_gap hs (TOField.le_of_lt hg) hm⟩)

theorem p3bn_markov_pos_iff {K : Type} [TOField K] (p : TreeN → Bool) :
    (𝟘 : TreeR K) < markovReal K p ↔ ∃ k, p k = true := by
  constructor
  · intro h
    exact exists_true_of_markovReal_apart (Or.inr h)
  · intro ⟨k,hk⟩
    apply (pos_iff _).2
    apply rpos_mk
    refine ⟨k,k,?_⟩
    intro m hm
    change eps k ≤ markovSeq (K := K) p m
    unfold markovSeq
    rw [found_of_true hk hm]
    exact eps_le_eps (findFirst_le_of_true m hk)

theorem p3bn_named_positive_trace_iff {K : Type} [TOField K] :
    (∀ c : TreeN → CSeq K, ∃ b : TreeN → Bool,
      ∀ n, b n = true ↔ (𝟘 : TreeR K) < mkR (c n)) ↔ r35SigmaOneComprehension := by
  constructor
  · intro hc t
    obtain ⟨b,hb⟩ := hc (fun n => ⟨markovSeq (t n),fun k => k,markovSeq_isMod (t n)⟩)
    exact ⟨b,fun n => (hb n).trans (p3bn_markov_pos_iff (K := K) (t n))⟩
  · intro hc c
    obtain ⟨b,hb⟩ := hc (fun n k => r35posGap (reg (c n)) k)
    refine ⟨b,fun n => ?_⟩
    rw [hb n, ← mkR_reg (c n)]
    exact (p3bn_named_pos_iff_gap (isRegular_reg (c n))).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bn_named_pos_iff_gap
#print axioms LocalStar.Rootless.p3bn_markov_pos_iff
#print axioms LocalStar.Rootless.p3bn_named_positive_trace_iff
