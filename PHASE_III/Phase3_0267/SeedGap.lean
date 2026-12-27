import Phase3_0267.SeedInvariant

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperFNativeBinary.SeedInvariant

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

def JointInput (u v : TreeN → Quad) : Prop := ∀ n, eval (u n) + eval (v n) = 𝟙

theorem rotor_input : JointInput weight counterWeight := by
  intro n
  rw [← eval_add,weights_complement,eval_const,ofQ_one]

def residueSum (a b : Q) (u v : TreeN → Quad) (n : TreeN) : F :=
    eval (run a u n).2 + eval (run b v n).2

def countSum (a b : Q) (u v : TreeN → Quad) (n : TreeN) : TreeN :=
    (run a u n).1 + (run b v n).1

private theorem cast_succ (n : TreeN) : cn (s n) = cn n + 𝟙 := by
  rw [add_comm]; rfl

theorem joint_prefix {u v : TreeN → Quad} (hw : JointInput u v) (n : TreeN) :
    eval (weightPrefix u n) + eval (weightPrefix v n) = ofQ (cn n) := by
  induction n with
  | nil =>
    change eval (qconst 𝟘) + eval (qconst 𝟘) = ofQ (𝟘 : Q)
    rw [eval_const,ofQ_zero,zero_add]
  | cons d n ih =>
    cases d
    change eval (qadd (weightPrefix u n) (u n)) + eval (qadd (weightPrefix v n) (v n))
      = ofQ (cn (s n))
    rw [eval_add,eval_add,add_add_add_comm,ih,hw,cast_succ,ofQ_add,ofQ_one]

theorem joint_ledger (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v) (n : TreeN) :
    ofQ (cn (countSum a b u v n)) + residueSum a b u v n = ofQ (cn n + (a+b)) := by
  unfold countSum residueSum
  rw [natCast_add,ofQ_add,add_add_add_comm,run_ledger,run_ledger,add_add_add_comm,
    joint_prefix hw,← ofQ_add,← ofQ_add,add_comm]

private theorem le_shift {x y t : F} (h : t+x ≤ t+y) : x ≤ y := by
  rw [TreeR.le_def,add_sub_add_left] at h
  exact h

private theorem integer_gap {k q : TreeN} {r : F} {t : Q}
    (h : ofQ (cn k) + r = ofQ (cn q + t)) :
    r ≤ ofQ t ∨ 𝟙 + ofQ t ≤ r := by
  rcases TreeN.le_or_lt q k with hq | hk
  · left
    apply le_shift (t := ofQ (cn k))
    rw [h,ofQ_add]
    exact TreeR.add_le_add_right _ (ofQ_le_ofQ (TOField.natCast_le hq))
  · right
    apply le_shift (t := ofQ (cn k))
    rw [h,← add_assoc,← ofQ_one,← ofQ_add,← cast_succ,ofQ_add (cn q)]
    exact TreeR.add_le_add_right _ (ofQ_le_ofQ (TOField.natCast_le (TreeN.succ_le_of_lt hk)))

theorem fractional_invariant (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v)
    (j : TreeN) (t : Q) (he : a+b = cn j + t) (n : TreeN) :
    residueSum a b u v n ≤ ofQ t ∨ 𝟙 + ofQ t ≤ residueSum a b u v n := by
  have h := joint_ledger a b hw n
  rw [he,← add_assoc,← natCast_add] at h
  exact integer_gap h

theorem uniform_gap (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v)
    (h0 : 𝟘 < a+b) (h1 : a+b ≠ 𝟙) (h2 : a+b < 𝟙+𝟙) :
    ∃ t : Q, 𝟘 < t ∧ t < 𝟙 ∧ ∀ n,
      residueSum a b u v n ≤ ofQ t ∨ 𝟙 + ofQ t ≤ residueSum a b u v n := by
  by_cases h : a+b ≤ 𝟙
  · refine ⟨a+b,h0,TOField.lt_of_le_of_ne h h1,fractional_invariant a b hw o _ ?_⟩
    change a+b = 𝟘 + (a+b)
    rw [zero_add]
  · have hh := TOField.add_lt_add_right (-𝟙) (show (𝟙 : Q) < a+b from h)
    have ht := TOField.add_lt_add_right (-𝟙) h2
    rw [add_neg_cancel] at hh
    rw [add_assoc 𝟙 𝟙,add_neg_cancel,add_zero] at ht
    refine ⟨a+b+ -𝟙,hh,ht,fractional_invariant a b hw TreeN.one _ ?_⟩
    rw [natCast_one,add_left_comm,add_neg_cancel,add_zero]

theorem impossible_complement (a b : Q) {u v : TreeN → Quad} (hw : JointInput u v)
    (h0 : 𝟘 < a+b) (h1 : a+b ≠ 𝟙) (h2 : a+b < 𝟙+𝟙) (n : TreeN) :
    residueSum a b u v n ≠ 𝟙 := by
  intro he
  obtain ⟨t,ht,hu,h⟩ := uniform_gap a b hw h0 h1 h2
  rcases h n with hl | hr
  · rw [he,← ofQ_one] at hl
    exact TreeR.not_lt_of_le hl (ofQ_lt_ofQ hu)
  · have hp := TreeR.add_lt_add_right (𝟙 : F) (ofQ_lt_ofQ ht)
    rw [ofQ_zero,zero_add,add_comm] at hp
    rw [he] at hr
    exact TreeR.not_lt_of_le hr hp

theorem left_irrational (c : Child (r248Arity o)) (a : Q) (n : TreeN) (q : Q) :
    eval (run a weight (s (s n))).2 ≠ ofQ q := by
  intro h
  have hh := run_ledger a weight (s (s n))
  rw [h] at hh
  apply prefix_irrational c n ((cn (run a weight (s (s n))).1 + q) + -a)
  rw [ofQ_add,ofQ_neg,ofQ_add,hh,add_right_comm,add_neg_cancel,zero_add]

private theorem unique_middle {k q : TreeN} {x y : F}
    (h : ofQ (cn k) + (x+y) = ofQ (cn q))
    (hx : 𝟘 ≤ x ∧ x ≤ 𝟙) (hy : 𝟘 ≤ y ∧ y ≤ 𝟙) (hx0 : x ≠ 𝟘) (hx1 : x ≠ 𝟙) :
    x+y = 𝟙 := by
  rcases TreeN.lt_or_eq_or_gt (s k) q with hlt | he | hgt
  · have hh := ofQ_le_ofQ (TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hlt))
    rw [cast_succ,cast_succ,ofQ_add,ofQ_add,ofQ_one,add_assoc,← h] at hh
    have hu := TreeR.le_trans (le_shift hh) (TreeR.add_le_add_left x hy.2)
    rw [add_comm x 𝟙] at hu
    exact False.elim (hx1 (TreeR.le_antisymm hx.2 (le_shift hu)))
  · rw [← he,cast_succ,ofQ_add,ofQ_one] at h
    exact add_left_cancel h
  · have hf : ¬ TreeN.PathLT k q := by
      intro hk
      exact TreeN.not_lt_of_le (TreeN.succ_le_of_lt hk) hgt
    rcases TreeN.le_or_lt q k with hq | hk
    · have hh := ofQ_le_ofQ (TOField.natCast_le (K := Q) hq)
      rw [← h] at hh
      have hh' : ofQ (cn k) + (x+y) ≤ ofQ (cn k) + 𝟘 := by rw [add_zero]; exact hh
      have hu := TreeR.le_trans (TreeR.add_le_add_left x hy.1) (le_shift hh')
      rw [add_zero] at hu
      exact False.elim (hx0 (TreeR.le_antisymm hu hx.1))
    · exact False.elim (hf hk)

theorem integer_complement (c : Child (r248Arity o)) (a b : Q)
    (ha : 𝟘 ≤ a ∧ a ≤ 𝟙) (hb : 𝟘 ≤ b ∧ b ≤ 𝟙)
    (j : TreeN) (he : a+b = cn j) (n : TreeN) :
    residueSum a b weight counterWeight (s (s n)) = 𝟙 := by
  have h := joint_ledger a b rotor_input (s (s n))
  rw [he,← natCast_add] at h
  refine unique_middle h (run_bounds a weight ha (fun i => (weights_bounds c i).1) _)
    (run_bounds b counterWeight hb (fun i => (weights_bounds c i).2) _) ?_ ?_
  · rw [← ofQ_zero]; exact left_irrational c a n 𝟘
  · rw [← ofQ_one]; exact left_irrational c a n 𝟙

theorem complement_iff (c : Child (r248Arity o)) (a b : Q)
    (ha : 𝟘 ≤ a ∧ a < 𝟙) (hb : 𝟘 ≤ b ∧ b < 𝟙) (n : TreeN) :
    residueSum a b weight counterWeight (s (s n)) = 𝟙 ↔ a+b = 𝟘 ∨ a+b = 𝟙 := by
  constructor
  · intro h
    have hl := TOField.add_le_add ha.1 hb.1
    rw [zero_add] at hl
    by_cases h0 : a+b ≤ 𝟘
    · exact Or.inl (TOField.le_antisymm h0 hl)
    have hu := TOField.lt_trans (TOField.add_lt_add_right b ha.2)
      (TOField.add_lt_add_left (𝟙 : Q) hb.2)
    have hne : ¬ a+b ≠ 𝟙 := fun h1 => impossible_complement a b rotor_input h0 h1 hu _ h
    right
    apply TOField.le_antisymm
    · by_cases h1 : a+b ≤ 𝟙
      · exact h1
      · exact False.elim (hne (Ne.symm (TOField.ne_of_lt h1)))
    · by_cases h1 : 𝟙 ≤ a+b
      · exact h1
      · exact False.elim (hne (TOField.ne_of_lt h1))
  · intro h
    have h' := integer_complement c a b ⟨ha.1,TOField.le_of_lt ha.2⟩ ⟨hb.1,TOField.le_of_lt hb.2⟩
    rcases h with h0 | h1
    · exact h' o h0 n
    · exact h' TreeN.one (h1.trans natCast_one.symm) n

end CNNA.PaperFNativeBinary.SeedInvariant
