import WordSign

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar

def QuadraticNE := ∀ a b c : R, a ≠ 𝟘 →
    ∃ z : C, eval₂ (real a) (real b) (real c) z = 𝟘

theorem quadratic_ne_iff_markov : QuadraticNE ↔ TreeR.MarkovPrinciple := by
    constructor
    · intro h
      apply (TreeR.inv_iff_markov (K := QStar)).mp
      intro a ha
      obtain ⟨z,hz⟩ := h a 𝟘 (-𝟙) ha
      rw [eval₂,show real 𝟘 = 𝟘 from rfl,add_zero,mul_assoc,real_neg] at hz
      have hh := congrArg Prod.fst (CRing.eq_of_add_neg_eq_zero hz)
      change a*(z*z).1 + -((𝟘:R)*(z*z).2) = 𝟙 at hh
      rw [zero_mul,neg_zero,add_zero] at hh
      exact ⟨(z*z).1,hh⟩
    · intro hm a b c ha
      obtain ⟨u,hu⟩ := (TreeR.inv_iff_markov (K := QStar)).mpr hm a ha
      exact ⟨first a b c u,(quadratic a b c u hu).2.2.1⟩

def StrictSign := ∀ c : R, disc (𝟙:R) 𝟘 c = 𝟘 ∨
    disc (𝟙:R) 𝟘 c < 𝟘 ∨ 𝟘 < disc (𝟙:R) 𝟘 c

theorem strict_sign_iff_lpo : StrictSign ↔ TreeR.LPO := by
    constructor
    · intro h
      apply (TreeR.zeroOrApart_iff_lpo (K := QStar)).mp
      intro d
      have hd := h (-(half*(half*d)))
      rw [disc_surjective] at hd
      exact hd
    · intro h c
      exact (TreeR.zeroOrApart_iff_lpo (K := QStar)).mpr h _

theorem equality_test_iff_wlpo : (∀ x : R, x = 𝟘 ∨ x ≠ 𝟘) ↔ TreeR.WLPO := by
    constructor
    · intro h p
      rcases h (TreeR.markovReal QStar p) with he|hne
      · exact Or.inl (TreeR.none_of_markovReal_eq_zero he)
      · exact Or.inr (fun hf => hne (TreeR.markovReal_eq_zero_of_none hf))
    · intro h x
      obtain ⟨s,hs,he⟩ := TreeR.exists_regular_rep x
      subst x
      rcases h (TreeR.gapTest s) with hf|hn
      · exact Or.inl (TreeR.eq_zero_of_no_gap hs hf)
      · apply Or.inr
        intro hz
        apply hn
        intro n
        apply TreeR.bool_false_of_ne_true
        intro ht
        exact TreeR.ne_of_apart (TreeR.apart_of_gap hs ht) hz

def MultiplicityDecision := ∀ c : R,
    first 𝟙 𝟘 c 𝟙 = second 𝟙 𝟘 c 𝟙 ∨ first 𝟙 𝟘 c 𝟙 ≠ second 𝟙 𝟘 c 𝟙

theorem multiplicity_iff_wlpo : MultiplicityDecision ↔ TreeR.WLPO := by
    have hs (c : R) := double_iff 𝟙 𝟘 c 𝟙 (one_mul _)
    constructor
    · intro h
      apply equality_test_iff_wlpo.mp
      intro d
      let c := -(half*(half*d))
      have he := (hs c).trans (show disc 𝟙 𝟘 c = 𝟘 ↔ d = 𝟘 by
          unfold c
          rw [disc_surjective])
      exact (h c).imp he.mp (fun hn hd => hn (he.mpr hd))
    · intro h c
      exact (equality_test_iff_wlpo.mpr h (disc 𝟙 𝟘 c)).imp
          (hs c).mpr (fun hn he => hn ((hs c).mp he))

def DisjointTests := ∀ p q : TreeN → Bool,
    (∀ m n, p m = true → q n = true → False) →
    (∀ m, p m = false) ∨ ∀ n, q n = false

theorem disjoint_zero_product (h : DisjointTests) : TreeR.ZeroProductDisjunction QStar := by
    intro x y he
    obtain ⟨f,hf,ef⟩ := TreeR.exists_regular_rep x
    obtain ⟨g,hg,eg⟩ := TreeR.exists_regular_rep y
    subst x
    subst y
    have hd : ∀ m n, TreeR.gapTest f m = true → TreeR.gapTest g n = true → False :=
        fun _ _ hm hn => TreeR.mul_ne_zero' (TreeR.ne_of_apart (TreeR.apart_of_gap hf hm))
            (TreeR.ne_of_apart (TreeR.apart_of_gap hg hn)) he
    exact (h _ _ hd).imp (TreeR.eq_zero_of_no_gap hf) (TreeR.eq_zero_of_no_gap hg)

theorem product_sign (h : TreeR.ZeroProductDisjunction QStar) (d : R) : 𝟘 ≤ d ∨ d ≤ 𝟘 := by
    let x := (root d).1
    let y := (root d).2
    have h₁ : x*x + -(y*y) = d := congrArg Prod.fst (real_square d)
    have h₂ : y*x + x*y = 𝟘 := congrArg Prod.snd (real_square d)
    rw [mul_comm y x] at h₂
    have hp : x*y = 𝟘 := by
        apply r166Real_eq_neg_zero
        apply CRing.add_right_cancel (c := x*y)
        rw [h₂,neg_add_cancel]
    rcases h x y hp with hx|hy
    · rw [hx,zero_mul,zero_add] at h₁
      have h' := TreeR.neg_le_neg (omegaReal_square_nonneg y)
      rw [neg_zero,h₁] at h'
      exact Or.inr h'
    · rw [hy,zero_mul,neg_zero,add_zero] at h₁
      rw [← h₁]
      exact Or.inl (omegaReal_square_nonneg x)

theorem sign_disjoint (h : ∀ d : R, 𝟘 ≤ d ∨ d ≤ 𝟘) : DisjointTests := by
    intro p q hd
    let x := TreeR.markovReal QStar p
    let y := TreeR.markovReal QStar q
    have hz (v : R) (hv : v*v ≤ 𝟘) : v = 𝟘 := by
        have he := TreeR.le_antisymm hv (omegaReal_square_nonneg v)
        exact omegaReal_square_eq_zero_iff v |>.mp he
    rcases h (x*x + -(y*y)) with hl|hu
    · apply Or.inr
      intro n
      apply TreeR.bool_false_of_ne_true
      intro hn
      have hx : x = 𝟘 := TreeR.markovReal_eq_zero_of_none
          (fun m => TreeR.bool_false_of_ne_true (fun hm => hd m n hm hn))
      rw [hx,zero_mul,zero_add] at hl
      have he := TreeR.neg_le_neg hl
      rw [neg_neg,neg_zero] at he
      have hf := TreeR.none_of_markovReal_eq_zero (hz y he) n
      rw [hn] at hf
      exact Bool.noConfusion hf
    · apply Or.inl
      intro m
      apply TreeR.bool_false_of_ne_true
      intro hm
      have hy : y = 𝟘 := TreeR.markovReal_eq_zero_of_none
          (fun n => TreeR.bool_false_of_ne_true (hd m n hm))
      rw [hy,zero_mul,neg_zero,add_zero] at hu
      have hf := TreeR.none_of_markovReal_eq_zero (hz x hu) m
      rw [hm] at hf
      exact Bool.noConfusion hf

theorem weak_sign_iff_disjoint :
        (∀ c : R, 𝟘 ≤ disc (𝟙:R) 𝟘 c ∨ disc (𝟙:R) 𝟘 c ≤ 𝟘) ↔ DisjointTests :=
    ⟨fun h => sign_disjoint (sign_reduction h),
        fun h _ => product_sign (disjoint_zero_product h) _⟩

def RealRootDecision := ∀ c : R, (∃ x : R, eval₂ 𝟙 𝟘 c x = 𝟘) ∨ ¬∃ x : R, eval₂ 𝟙 𝟘 c x = 𝟘

theorem real_root_decision_iff_wlpo : RealRootDecision ↔ TreeR.WLPO := by
    constructor
    · intro h
      apply equality_test_iff_wlpo.mp
      intro y
      let c := -(half*(half*(-(y*y))))
      have eq : disc 𝟙 𝟘 c = -(y*y) := disc_surjective _
      have hh : (∃ x : R, eval₂ 𝟙 𝟘 c x = 𝟘) ↔ y = 𝟘 := by
          rw [real_root_iff 𝟙 𝟘 c 𝟙 (one_mul _),eq]
          constructor
          · intro hy
            have ht := TreeR.neg_le_neg hy
            rw [neg_neg,neg_zero] at ht
            exact (omegaReal_square_eq_zero_iff y).mp
                (TreeR.le_antisymm ht (omegaReal_square_nonneg y))
          · intro hy
            rw [hy,zero_mul,neg_zero]
            exact TreeR.le_refl _
      exact (h c).imp hh.mp (fun hn hy => hn (hh.mpr hy))
    · intro h c
      have hh := (real_root_iff 𝟙 𝟘 c 𝟙 (one_mul _)).trans (root_is_real_iff _).symm
      exact (equality_test_iff_wlpo.mpr h _).imp hh.mpr (fun hn he => hn (hh.mp he))

def RealFactorMembership := ∀ r s z : R,
    (z + -r)*(z + -s) = 𝟘 → z = r ∨ z = s

theorem factor_membership_iff_disjoint : RealFactorMembership ↔ DisjointTests := by
    constructor
    · intro h
      apply sign_disjoint
      apply product_sign
      intro x y he
      have hh : (𝟘 + -x)*(𝟘 + -y) = 𝟘 := by
          rw [zero_add,zero_add,neg_mul_neg,he]
      exact (h x y 𝟘 hh).imp Eq.symm Eq.symm
    · intro h r s z he
      exact (disjoint_zero_product h _ _ he).imp eq_of_add_neg_eq_zero eq_of_add_neg_eq_zero

end CNNA.WordPolar
