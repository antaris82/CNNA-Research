import Phase3_0210.CompressedLeakage
-- CL-53 (claim e912ee52d1644049acca8ef095580056): accepted candidate C53Decisions.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar

theorem c53_scalar_wlpo : (∀ x : F, x = 𝟘 ∨ x ≠ 𝟘) ↔ TreeR.WLPO := by
  constructor
  · intro hd t
    rcases hd (TreeR.markovReal QStar t) with hz | hn
    · exact Or.inl (TreeR.none_of_markovReal_eq_zero hz)
    · exact Or.inr (fun ha => hn (TreeR.markovReal_eq_zero_of_none ha))
  · intro hd x
    obtain ⟨s, hs, e⟩ := TreeR.exists_regular_rep x
    subst e
    rcases hd (TreeR.gapTest s) with hz | hn
    · exact Or.inl (TreeR.eq_zero_of_no_gap hs hz)
    · refine Or.inr (fun he => hn fun i => TreeR.bool_false_of_ne_true ?_)
      exact fun hi => TreeR.ne_of_apart (TreeR.apart_of_gap hs hi) he

section
variable (p : N) (b d : TreeN) (h : TreeN.PathLT b d)
variable (c : Child (r248Arity b)) (w : R248Word b)
include h

theorem c53_leak_zero (t : F) :
    c53Leak p b d c w t = 𝟘 ↔ t = 𝟘 := by
  rw [c53_leak_formula p b d (TreeN.le_of_lt h)]
  constructor
  · intro he
    have hn : c53Gain p b d c w ≠ 𝟘 := TreeR.ne_of_apart (Or.inr (c53_gain_positive p b d h c w))
    exact TreeR.eq_of_not_not_eq (fun ht => TreeR.mul_ne_zero' hn (TreeR.mul_ne_zero' ht ht) he)
  · intro he
    rw [he,zero_mul,mul_zero]

theorem c53_leak_positive (t : F) :
    𝟘 < c53Leak p b d c w t ↔ TreeR.RApart t 𝟘 := by
  have hn : 𝟘 ≤ c53Leak p b d c w t := by
    unfold c53Leak
    rw [c53_energy_split]
    exact omegaHaarCompletion_energy_nonneg _ _
  rw [c53_leak_formula p b d (TreeN.le_of_lt h)] at hn ⊢
  constructor
  · intro ht
    exact TreeR.apart_of_apart_mul_left (TreeR.apart_of_apart_mul_right (Or.inr ht))
  · intro ht
    have hk : TreeR.RApart (c53Gain p b d c w) 𝟘 := Or.inr (c53_gain_positive p b d h c w)
    rcases TreeR.apart_mul hk (TreeR.apart_mul ht ht) with hl | hp
    · exact (TreeR.not_lt_of_le hn hl).elim
    · exact hp


theorem c53_rational_leak_decidable (q : QStar) :
    c53Leak p b d c w (TreeR.ofQ q) = 𝟘 ∨ 𝟘 < c53Leak p b d c w (TreeR.ofQ q) := by
  cases decEqK q 𝟘 with
  | isTrue hz =>
    exact Or.inl ((c53_leak_zero p b d h c w _).mpr (by rw [hz,TreeR.ofQ_zero]))
  | isFalse hn =>
    apply Or.inr
    apply (c53_leak_positive p b d h c w _).mpr
    rw [← TreeR.ofQ_zero]
    rcases TOField.lt_or_le q 𝟘 with ht | ht
    · exact Or.inl (TreeR.ofQ_lt_ofQ ht)
    · exact Or.inr (TreeR.ofQ_lt_ofQ (TOField.lt_of_le_of_ne ht (Ne.symm hn)))

theorem c53_leak_wlpo :
    (∀ t : F, c53Leak p b d c w t = 𝟘 ∨ c53Leak p b d c w t ≠ 𝟘) ↔ TreeR.WLPO := by
  apply Iff.trans _ c53_scalar_wlpo
  constructor
  · intro hd t
    have he := c53_leak_zero p b d h c w t
    exact (hd t).elim (fun hz => Or.inl (he.mp hz)) (fun hn => Or.inr (fun h => hn (he.mpr h)))
  · intro hd t
    have he := c53_leak_zero p b d h c w t
    exact (hd t).elim (fun hz => Or.inl (he.mpr hz)) (fun hn => Or.inr (fun h => hn (he.mp h)))

theorem c53_leak_markov :
    (∀ t : F, c53Leak p b d c w t ≠ 𝟘 → 𝟘 < c53Leak p b d c w t) ↔ TreeR.MarkovPrinciple := by
  apply Iff.trans _ (TreeR.neImpliesApart_iff_markov (K := QStar))
  constructor
  · intro hd t hn
    exact (c53_leak_positive p b d h c w t).mp
      (hd t (fun hz => hn ((c53_leak_zero p b d h c w t).mp hz)))
  · intro hd t hn
    exact (c53_leak_positive p b d h c w t).mpr
      (hd t (fun hz => hn ((c53_leak_zero p b d h c w t).mpr hz)))

theorem c53_leak_lpo :
    (∀ t : F, c53Leak p b d c w t = 𝟘 ∨ 𝟘 < c53Leak p b d c w t) ↔ TreeR.LPO := by
  apply Iff.trans _ (TreeR.zeroOrApart_iff_lpo (K := QStar))
  constructor
  · intro hd t
    exact (hd t).elim (fun hz => Or.inl ((c53_leak_zero p b d h c w t).mp hz))
      (fun hp => Or.inr ((c53_leak_positive p b d h c w t).mp hp))
  · intro hd t
    exact (hd t).elim (fun hz => Or.inl ((c53_leak_zero p b d h c w t).mpr hz))
      (fun hp => Or.inr ((c53_leak_positive p b d h c w t).mpr hp))

end

theorem c53_lpo_all_initially_regional (p : N) (b d : TreeN) (h : TreeN.PathLT b d)
    (c : Child (r248Arity b)) (w : R248Word b) :
    (∀ a f x, omegaHaarCompletion_reminimize p a x = x →
      c53Defect p a f x = 𝟘 ∨ 𝟘 < c53Defect p a f x) ↔ TreeR.LPO := by
  constructor
  · intro all
    apply (c53_leak_lpo p b d h c w).mp
    intro t
    have hm := r249_eta_angleMode p b d (TreeN.le_of_lt h) (c::w)
    exact all _ _ _ (c53_angle_scale p _ _ _ t _ hm).1
  · intro hl a f x _
    have hd := (TreeR.zeroOrApart_iff_lpo (K := QStar)).mpr hl (c53Defect p a f x)
    rcases hd with hz | hn | hp
    · exact Or.inl hz
    · have hnn : 𝟘 ≤ c53Defect p a f x := by
        rw [c53_energy_split]
        exact omegaHaarCompletion_energy_nonneg _ _
      exact (TreeR.not_lt_of_le hnn hn).elim
    · exact Or.inr hp

end LocalStar.Rootless

