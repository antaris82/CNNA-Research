import Phase3_0183.GenesisDRPCountBridge
import TreeAnalysis.FoundationsClosure
-- CL-13a (claim 54d6232214f4463eb83736538c6adb47): accepted candidate GenesisDRPExactRealDrain.lean, body verbatim.

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "R[" K "]" => TreeR K

variable {K : Type} [TOField K]

def ffDRPExactRealDrainSpec (x : R[K]) (n : TreeN) (r : R[K]) : Prop :=
  TreeR.natR n + r = x ∧ 𝟘 ≤ r ∧ r < 𝟙

def ffDRPExactRealUnitDrain (K : Type) [TOField K] : Prop :=
  ∀ x : R[K], 𝟘 ≤ x → x ≤ 𝟙 → ∃ n r, ffDRPExactRealDrainSpec x n r

private theorem ff_drp_exact_real_nat_nonneg (n : TreeN) :
    (𝟘 : R[K]) ≤ TreeR.natR n :=
  TreeR.ofQ_le_ofQ (TOField.natCast_nonneg n)

private theorem ff_drp_exact_real_nat_cons (c : UnitChild) (n : TreeN) :
    (TreeR.natR (c :: n) : R[K]) = 𝟙 + TreeR.natR n := by
  change TreeR.ofQ (natCast (c :: n)) = TreeR.ofQ 𝟙 + TreeR.ofQ (natCast n)
  rw [← TreeR.ofQ_add, natCast_cons]

theorem ff_drp_exact_real_drain_cases {x r : R[K]} (h₁ : x ≤ 𝟙)
    {n : TreeN} (h : ffDRPExactRealDrainSpec x n r) :
    (x < 𝟙 ∧ n = TreeN.zero ∧ r = x) ∨ (x = 𝟙 ∧ n = TreeN.one ∧ r = 𝟘) := by
  obtain ⟨hb, hr, hlt⟩ := h
  cases n with
  | nil =>
    change 𝟘 + r = x at hb
    rw [zero_add] at hb
    exact Or.inl ⟨hb ▸ hlt, rfl, hb⟩
  | cons c n =>
    have hn : (𝟙 : R[K]) ≤ TreeR.natR (c :: n) := by
      rw [ff_drp_exact_real_nat_cons]
      have h := TreeR.add_le_add_left (𝟙 : R[K]) (ff_drp_exact_real_nat_nonneg n)
      rw [add_zero] at h
      exact h
    have hc : (TreeR.natR (c :: n) : R[K]) ≤ x := by
      have h := TreeR.add_le_add_left (TreeR.natR (c :: n)) hr
      rw [add_zero, hb] at h
      exact h
    have hx : x = 𝟙 := TreeR.le_antisymm h₁ (TreeR.le_trans hn hc)
    have he : (TreeR.natR (c :: n) : R[K]) = 𝟙 :=
      TreeR.le_antisymm (TreeR.le_trans hc h₁) hn
    refine Or.inr ⟨hx, TreeR.natR_injective (he.trans TreeR.natR_one.symm), ?_⟩
    rw [he, hx] at hb
    exact add_left_cancel (hb.trans (add_zero _).symm)

theorem ff_drp_exact_real_drain_unique {x r t : R[K]} (h₁ : x ≤ 𝟙)
    {n k : TreeN} (hn : ffDRPExactRealDrainSpec x n r)
    (hk : ffDRPExactRealDrainSpec x k t) : n = k ∧ r = t := by
  rcases ff_drp_exact_real_drain_cases h₁ hn with ⟨hl, hn, hr⟩ | ⟨he, hn, hr⟩
  · rcases ff_drp_exact_real_drain_cases h₁ hk with ⟨_, hk, ht⟩ | ⟨he, _, _⟩
    · exact ⟨hn.trans hk.symm, hr.trans ht.symm⟩
    · exact False.elim (TreeR.lt_irrefl 𝟙 (he ▸ hl))
  · rcases ff_drp_exact_real_drain_cases h₁ hk with ⟨hl, _, _⟩ | ⟨_, hk, ht⟩
    · exact False.elim (TreeR.lt_irrefl 𝟙 (he ▸ hl))
    · exact ⟨hn.trans hk.symm, hr.trans ht.symm⟩

theorem ff_drp_exact_unit_threshold {x : R[K]} (hx : 𝟘 ≤ x) (h₁ : x ≤ 𝟙) :
    (∃ n r, ffDRPExactRealDrainSpec x n r) ↔ x < 𝟙 ∨ x = 𝟙 := by
  constructor
  · intro ⟨n, r, h⟩
    rcases ff_drp_exact_real_drain_cases h₁ h with hl | he
    · exact Or.inl hl.1
    · exact Or.inr he.1
  · rintro (hl | he)
    · exact ⟨TreeN.zero, x, zero_add x, hx, hl⟩
    · subst x
      exact ⟨TreeN.one, 𝟘, (add_zero _).trans TreeR.natR_one, TreeR.le_refl _, TreeR.zero_lt_one⟩

private theorem ff_drp_markov_bounds (p : TreeN → Bool) :
    (𝟘 : R[K]) ≤ TreeR.markovReal K p ∧ TreeR.markovReal K p ≤ 𝟙 := by
  constructor
  · apply (TreeR.nonneg_iff _).2
    apply TreeR.rnonneg_mk
    apply seqNonneg_of_eventually_nonneg TreeN.zero
    intro n _
    exact TreeR.markovSeq_nonneg p n
  · change TreeR.RNonneg ((𝟙 : R[K]) + -TreeR.markovReal K p)
    apply TreeR.rnonneg_mk
    apply seqNonneg_of_eventually_nonneg TreeN.zero
    intro n _
    change 𝟘 ≤ (𝟙 : K) + -TreeR.markovSeq p n
    apply TOField.sub_nonneg_of_le
    unfold TreeR.markovSeq
    cases p (TreeQ.findFirst p n)
    · exact TOField.zero_le_one
    · exact eps_le_one _

theorem ff_drp_exact_real_unit_drain_iff_lpo :
    ffDRPExactRealUnitDrain K ↔ TreeR.LPO := by
  constructor
  · intro drain p
    let m := TreeR.markovReal K p
    have hm : 𝟘 ≤ m ∧ m ≤ 𝟙 := ff_drp_markov_bounds p
    let x : R[K] := 𝟙 + -m
    have h₀ : 𝟘 ≤ x := (TreeR.nonneg_iff x).2 hm.2
    have hdiff : (𝟙 : R[K]) + -x = m := by
      dsimp only [x]
      rw [neg_sub', add_comm m (-𝟙), ← add_assoc, add_neg_cancel, zero_add]
    have h₁ : x ≤ 𝟙 := by
      change TreeR.RNonneg ((𝟙 : R[K]) + -x)
      rw [hdiff]
      exact (TreeR.nonneg_iff m).1 hm.1
    rcases (ff_drp_exact_unit_threshold h₀ h₁).1 (drain x h₀ h₁) with hl | he
    · apply Or.inl
      have hp : TreeR.RPos ((𝟙 : R[K]) + -x) := hl
      rw [hdiff] at hp
      exact TreeR.exists_true_of_markovReal_apart (Or.inr ((TreeR.pos_iff m).2 hp))
    · apply Or.inr
      have hz : m = 𝟘 := hdiff.symm.trans (he ▸ add_neg_cancel (𝟙 : R[K]))
      exact TreeR.none_of_markovReal_eq_zero hz
  · intro hl x hx h₁
    apply (ff_drp_exact_unit_threshold hx h₁).2
    rcases (TreeR.trichotomy_iff_lpo (K := K)).2 hl x 𝟙 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (TreeR.not_lt_of_le h₁ h)

theorem ff_drp_closed_remainder_unit {x : R[K]} (hx : 𝟘 ≤ x) (h₁ : x ≤ 𝟙) :
    ∃ (n : TreeN) (r : R[K]), TreeR.natR n + r = x ∧ 𝟘 ≤ r ∧ r ≤ 𝟙 :=
  ⟨TreeN.zero, x, zero_add x, hx, h₁⟩

theorem ff_drp_exact_real_drain_rational_agreement (q : QStar) (hq : 𝟘 ≤ q) :
    ffDRPExactRealDrainSpec (TreeR.ofQ q) (ffDRPUnitCount q).1
      (TreeR.ofQ (ffDRPUnitCount q).2) := by
  obtain ⟨hb, h₀, h₁⟩ := ff_drp_unit_count_spec q hq
  refine ⟨?_, TreeR.ofQ_le_ofQ h₀, TreeR.ofQ_lt_ofQ h₁⟩
  change TreeR.ofQ (natCast (ffDRPUnitCount q).1) + TreeR.ofQ (ffDRPUnitCount q).2 = TreeR.ofQ q
  rw [← TreeR.ofQ_add, hb]

end LocalStar.Rootless
