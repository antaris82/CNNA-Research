import TreeAnalysis.Instances

open CSR CRing TField TOField TreeR
namespace CNNA.PaperERegeneration
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "C" => TreeR.natR (K := QStar)

private theorem c_succ (n : TreeN) : C (s n) = 𝟙 + C n := by
    change ofQ ((𝟙 : QStar) + natCast n) = _
    rw [ofQ_add,ofQ_one]
    rfl

theorem finite_bound {κ : F} (hκ : 𝟙 < κ) (L : TreeN → F)
    (h0 : 𝟘 < L o) (hi : ∀ t, L t ≤ 𝟙) (mono : ∀ t, L t ≤ L (s t))
    (grow : ∀ t, L (s t) < 𝟙 → κ * L t ≤ L (s t))
    (n : TreeN) (hn : 𝟙 ≤ C n * ((κ + -𝟙) * L o)) : L n = 𝟙 := by
    have hpos : (𝟘:F) < κ + -𝟙 := by
        have hh := TreeR.add_lt_add_right (-𝟙) hκ
        rwa [add_neg_cancel] at hh
    let d := (κ + -𝟙) * L o
    have lower (t : TreeN) : L o ≤ L t := by
        induction t with
        | nil => exact TreeR.le_refl _
        | cons h t ih =>
            cases h
            exact TreeR.le_trans ih (mono t)
    have estimate (t : TreeN) (ht : L t < 𝟙) : C t * d ≤ L t := by
        induction t with
        | nil =>
            change C o * d ≤ L o
            rw [show C o = 𝟘 from ofQ_zero,zero_mul]
            exact TreeR.le_of_lt h0
        | cons h t ih =>
            cases h
            have prev := ih (TreeR.lt_of_le_of_lt (mono t) ht)
            have inv := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hpos) (lower t)
            have hs := TreeR.add_le_add inv prev
            rw [right_distrib κ (-𝟙) (L t),neg_mul,one_mul,add_assoc,neg_add_cancel,add_zero] at hs
            change C (s t) * d ≤ L (s t)
            rw [c_succ,right_distrib,one_mul]
            exact TreeR.le_trans hs (grow t ht)
    apply TreeR.le_antisymm (hi n)
    apply TreeR.le_of_not_lt
    intro ht
    exact TreeR.not_lt_of_le (TreeR.le_trans hn (estimate n ht)) ht

theorem finite_growth {κ : F} (hκ : 𝟙 < κ) (L : TreeN → F)
    (h0 : 𝟘 < L o) (hi : ∀ t, L t ≤ 𝟙) (mono : ∀ t, L t ≤ L (s t))
    (grow : ∀ t, L (s t) < 𝟙 → κ * L t ≤ L (s t)) :
    ∃ n : TreeN, ∀ m : TreeN, L (n+m) = 𝟙 := by
    have hpos : (𝟘:F) < κ + -𝟙 := by
        have hh := TreeR.add_lt_add_right (-𝟙) hκ
        rwa [add_neg_cancel] at hh
    have hd := TreeR.mul_lt_mul_of_pos_left hpos h0
    rw [mul_zero] at hd
    obtain ⟨di,hi'⟩ := TreeR.exists_inv_of_apart (Or.inr hd : RApart _ 𝟘)
    obtain ⟨n,hn⟩ := TreeR.archimedean di
    have h := TreeR.mul_lt_mul_of_pos_left hd hn
    rw [hi',mul_comm] at h
    refine ⟨n,fun m => ?_⟩
    induction m with
    | nil =>
        change L (n+o) = 𝟙
        rw [TreeN.add_zero]
        exact finite_bound hκ L h0 hi mono grow n (TreeR.le_of_lt h)
    | cons h' m ih =>
        cases h'
        change L (n+s m) = 𝟙
        rw [TreeN.add_succ]
        apply TreeR.le_antisymm (hi _)
        rw [← ih]
        exact mono _

end CNNA.PaperERegeneration
