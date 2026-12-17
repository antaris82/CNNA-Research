import Bridge.WordApproximation.MultiCross
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/18203a69f65f41708fa208fa6ab8cdc8/WeakCross.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.WeakCross.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open TreeR LocalStar LocalStar.Rootless

namespace CNNAComparison.CL72
noncomputable section

local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => p3psWord

private theorem c72_strength_le_nine_twentieth (p : Node) (q a : Cut) (F : R252RankData p q a)
    (hl₁ : realValue F.l ≤ (1:ℝ)/20) :
    Real.sqrt (4*((1-realValue F.l)*realValue F.l)) ≤ (9:ℝ)/20 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num,?_⟩
    nlinarith only [hl₁,sq_nonneg (realValue F.l)]

private theorem c72_weak_reverse_crossing (p : Node) (q a : Cut) (F : R252RankData p a q)
    (hl₁ : realValue F.l ≤ (1:ℝ)/20) :
    supportsCrossingWeight p q a ((9:ℝ)/20) := by
    refine ⟨by norm_num,fun x => ?_⟩
    have hc := (c72_reverse_crossed_letter_weight p q a F).2 x
    exact hc.trans (mul_le_mul_of_nonneg_right (c72_strength_le_nine_twentieth p a q F hl₁)
      (Real.sqrt_nonneg _))

private abbrev fourIndex : TreeN := TreeN.two
private abbrev fiveIndex : TreeN := TreeN.succ fourIndex
private abbrev firstFour : Child (r248Arity fourIndex) := Child.first (TreeN.zero_lt_succ _)

private theorem c72_numeric_nat_cast (n : TreeN) :
    rationalValue (TField.natCast n) = (count n : ℝ) := by
    induction n with
    | nil =>
      change rationalValue 𝟘 = ((0 : ℕ) : ℝ)
      rw [Nat.cast_zero]
      exact rational_zero
    | cons c n ih =>
      change rationalValue (𝟙 + TField.natCast n) = ((count n + 1 : ℕ) : ℝ)
      rw [rational_add,rational_one,ih,Nat.cast_succ,add_comm]

private theorem c72_numeric_inv (x : QStar) :
    rationalValue (TField.inv x) = (rationalValue x)⁻¹ := by
    by_cases h : x = 𝟘
    · rw [h,TField.inv_zero,rational_zero,inv_zero]
    · have hq : rationalValue x ≠ 0 := by
        intro he
        apply h
        exact rational_injective (he.trans rational_zero.symm)
      rw [← one_div]
      apply (eq_div_iff hq).2
      rw [mul_comm,← rational_mul,TField.mul_inv_cancel' h,rational_one]

private theorem c72_numeric_four : rationalValue (r249P fourIndex) = 4 := by
    rw [c72_numeric_nat_cast]
    rfl

private theorem c72_numeric_profile : rationalValue (r248CEnergy fourIndex fiveIndex) = (3:ℝ)/64 := by
    unfold r248CEnergy
    simp only [rational_add,rational_mul,rational_neg,c72_numeric_inv,c72_numeric_nat_cast]
    change (4:ℝ)⁻¹*4⁻¹*(3*((5 + -4)*4⁻¹)) = 3/64
    norm_num

private theorem c72_numeric_norm_one : rationalValue (r249NormSq fourIndex TreeN.one) = 1 := by
    change rationalValue ((TField.inv (r249P fourIndex)*TField.inv (r249P fourIndex))*𝟘+𝟙) = _
    simp only [rational_add,rational_mul,rational_zero,rational_one,mul_zero,zero_add]

private theorem c72_numeric_norm_two : rationalValue (r249NormSq fourIndex TreeN.two) = (17:ℝ)/16 := by
    change rationalValue ((TField.inv (r249P fourIndex)*TField.inv (r249P fourIndex))*
      r249NormSq fourIndex TreeN.one+𝟙) = _
    rw [rational_add,rational_mul,rational_mul,c72_numeric_inv,c72_numeric_four,
      c72_numeric_norm_one,rational_one]
    norm_num

private theorem c72_weak_path_weight (p v : Node) (w : R248Word fourIndex)
    (hw : Word.depth (firstFour::w) = TreeN.one ∨ Word.depth (firstFour::w) = TreeN.two) :
    supportsCrossingWeight p (r249Deep v fourIndex fiveIndex (firstFour::w)) (r249Base v fourIndex) (9/20) := by
    let F := r252RebaseData (r252PathData v fourIndex fiveIndex (TreeN.lt_succ_self _) firstFour w) p
    apply c72_weak_reverse_crossing p _ _ F
    change realValue (TreeR.ofQ (r249Lambda fourIndex fiveIndex (Word.depth (firstFour::w)))) ≤ _
    rw [real_ofQ,rational_mul,c72_numeric_profile]
    rcases hw with he | he
    · rw [he,c72_numeric_norm_one]
      norm_num
    · rw [he,c72_numeric_norm_two]
      norm_num

theorem c72_two_weak_crossings_geometry (v : Node) :
    let q := r249Deep v fourIndex fiveIndex [firstFour,firstFour]
    let m := omegaSelectedWordNode TreeN.zero v [firstFour]
    R251Cross (r249Base v fourIndex) q ∧ R251Cross (r249Base m fourIndex) q ∧
      r249Base v fourIndex ≠ r249Base m fourIndex := by
    let m := omegaSelectedWordNode TreeN.zero v [firstFour]
    refine ⟨⟨v,fourIndex,fiveIndex,firstFour,[firstFour],TreeN.lt_succ_self _,rfl,rfl⟩,
      ⟨m,fourIndex,fiveIndex,firstFour,[],TreeN.lt_succ_self _,rfl,rfl⟩,?_⟩
    intro h
    have hm : m = v := (congrArg OmegaHaarAnchorIndex.root h).symm
    have hh := omega_no_forward_cycle TreeN.zero v [firstFour.idx] hm
    cases hh

theorem c72_two_distinct_weak_crossings_gap (p v : Node) (x : Vec p)
    (hx : P p (r249Deep v fourIndex fiveIndex [firstFour, firstFour]) x = Z p) :
    let q := r249Deep v fourIndex fiveIndex [firstFour,firstFour]
    let m := omegaSelectedWordNode TreeN.zero v [firstFour]
    energy p (P p q (W p [r249Base v fourIndex,r249Base m fourIndex] x)) ≤
      ((81:ℝ)/100)*energy p x := by
    dsimp only
    let q := r249Deep v fourIndex fiveIndex [firstFour,firstFour]
    let m := omegaSelectedWordNode TreeN.zero v [firstFour]
    have hm : r249Deep m fourIndex fiveIndex [firstFour] = q := rfl
    let w : List (Cut × ℝ) := [(r249Base v fourIndex,9/20),(r249Base m fourIndex,9/20)]
    have hb (a : Cut × ℝ) (ha : a ∈ w) : supportsCrossingWeight p q a.1 a.2 := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact c72_weak_path_weight p v [firstFour] (Or.inr rfl)
      · rcases List.mem_cons.mp ha with rfl | hd
        · rw [← hm]
          exact c72_weak_path_weight p m [] (Or.inl rfl)
        · exact (List.not_mem_nil hd).elim
    have hh := c72_multi_cross_retained p q w hb x hx
    change energy p (P p q (W p [r249Base v fourIndex,r249Base m fourIndex] x)) ≤
      ((9/20:ℝ)+(9/20+0))^2*energy p x at hh
    norm_num at hh
    exact hh

end
end CNNAComparison.CL72

#print axioms CNNAComparison.CL72.c72_two_distinct_weak_crossings_gap

#print axioms CNNAComparison.CL72.c72_two_weak_crossings_geometry
