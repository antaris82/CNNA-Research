import LocalStar.ScalarStrength

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

section
variable {K : Type} [TOField K]

theorem p3x_sq_one_factor (a : TreeR K) (h : a*a = 𝟙) :
    (a + -𝟙)*(a + 𝟙) = 𝟘 := by
  rw [right_distrib,left_distrib,left_distrib,h,mul_one,neg_mul,one_mul,mul_one]
  rw [add_assoc,← add_assoc a (-a),add_neg_cancel,zero_add,add_neg_cancel]

theorem p3x_sq_one_imp (a : TreeR K) (h : a*a = 𝟙) (hne : a ≠ 𝟙) : a = -𝟙 := by
  have hz : a + -𝟙 ≠ 𝟘 := fun hc => hne (eq_of_add_neg_eq_zero hc)
  have h2 : a + 𝟙 = 𝟘 := TreeR.eq_zero_of_mul_eq_zero_of_ne hz (p3x_sq_one_factor a h)
  have h3 := congrArg (fun z : TreeR K => z + -𝟙) h2
  try dsimp only at h3
  rw [add_assoc,add_neg_cancel,add_zero,zero_add] at h3
  exact h3

theorem p3x_sq_one_imp_pos (a : TreeR K) (h : a*a = 𝟙) (hne : a ≠ -𝟙) : a = 𝟙 := by
  have hn : -a ≠ 𝟙 := by
    intro he
    apply hne
    have hh := congrArg (fun z : TreeR K => -z) he
    try dsimp only at hh
    rw [neg_neg] at hh
    exact hh
  have hh := congrArg (fun z : TreeR K => -z)
    (p3x_sq_one_imp (-a) (by rw [neg_mul_neg,h]) hn)
  try dsimp only at hh
  simp only [neg_neg] at hh
  exact hh

theorem p3x_rat_neg_one_lt_one : (-𝟙 : K) < 𝟙 := by
  have h : (-𝟙 : K) < -𝟘 := TOField.neg_lt_neg TOField.zero_lt_one
  rw [neg_zero] at h
  exact TOField.lt_trans h TOField.zero_lt_one

theorem p3x_real_neg_one_lt_one : (-𝟙 : TreeR K) < 𝟙 := by
  have h := TreeR.ofQ_lt_ofQ (p3x_rat_neg_one_lt_one (K := K))
  rw [TreeR.ofQ_neg,TreeR.ofQ_one] at h
  exact h

def p3xUnitSign (b : Bool) : TreeR K := if b then 𝟙 else -𝟙

theorem p3x_unit_sign_injective (b c : Bool) (h : p3xUnitSign (K := K) b = p3xUnitSign c) : b = c := by
  have hn : (-𝟙 : TreeR K) ≠ 𝟙 := by
    intro he
    have hh := p3x_real_neg_one_lt_one (K := K)
    rw [he] at hh
    exact TreeR.lt_irrefl _ hh
  cases b <;> cases c
  · rfl
  · exact False.elim (hn h)
  · exact False.elim (hn h.symm)
  · rfl

theorem p3x_unit_sign_spec (a : TreeR K) (b : Bool) (h : a*a = 𝟙)
    (hb : (b = true → (-𝟙 : TreeR K) < a) ∧ (b = false → a < 𝟙)) : a = p3xUnitSign b := by
  cases b with
  | false =>
    change a = -𝟙
    apply p3x_sq_one_imp a h
    intro he
    have hh := hb.2 rfl
    rw [he] at hh
    exact TreeR.lt_irrefl _ hh
  | true =>
    change a = 𝟙
    apply p3x_sq_one_imp_pos a h
    intro he
    have hh := hb.1 rfl
    rw [he] at hh
    exact TreeR.lt_irrefl _ hh

def p3xRepBit (c : CSeq K) : Bool :=
  LocalStar.Scalar.decideBit (-𝟙) 𝟙 (approxAt c (TreeN.succ (LocalStar.Scalar.gapIndex (-𝟙 : K) 𝟙)))

theorem p3x_rep_bit_spec (c : CSeq K) (h : mkR c * mkR c = 𝟙) : mkR c = p3xUnitSign (p3xRepBit c) := by
  apply p3x_unit_sign_spec _ _ h
  have hs := LocalStar.Scalar.decideBit_spec (p3x_rat_neg_one_lt_one (K := K))
    (approxAt_close c (TreeN.succ (LocalStar.Scalar.gapIndex (-𝟙 : K) 𝟙)))
  rw [TreeR.ofQ_neg,TreeR.ofQ_one] at hs
  exact hs

theorem p3x_unit_bit_unique (a : TreeR K) (h : a*a = 𝟙) (b c : Bool)
    (hb : a*a = 𝟙 → a = p3xUnitSign b) (hc : a*a = 𝟙 → a = p3xUnitSign c) : b = c :=
  p3x_unit_sign_injective b c ((hb h).symm.trans (hc h))

def p3xUnitBitData (a : TreeR K) (h : a*a = 𝟙) : {b : Bool // a*a = 𝟙 → a = p3xUnitSign b} :=
  LocalStar.Scalar.uniqueBit (fun y b => y*y = 𝟙 → y = p3xUnitSign b)
    p3xRepBit p3x_rep_bit_spec a (p3x_unit_bit_unique a h)

def p3xUnitBit (a : TreeR K) (h : a*a = 𝟙) : Bool := (p3xUnitBitData a h).1

theorem p3x_unit_bit_read (a : TreeR K) (h : a*a = 𝟙) : a = p3xUnitSign (p3xUnitBit a h) :=
  (p3xUnitBitData a h).2 h

theorem p3x_sq_one_cases (a : TreeR K) (h : a*a = 𝟙) : a = 𝟙 ∨ a = -𝟙 := by
  cases hb : p3xUnitBit a h with
  | false =>
    have hh := p3x_unit_bit_read a h
    rw [hb] at hh
    exact Or.inr hh
  | true =>
    have hh := p3x_unit_bit_read a h
    rw [hb] at hh
    exact Or.inl hh

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3x_sq_one_factor
#print axioms LocalStar.Rootless.p3x_sq_one_imp
#print axioms LocalStar.Rootless.p3x_sq_one_imp_pos
#print axioms LocalStar.Rootless.p3x_rat_neg_one_lt_one
#print axioms LocalStar.Rootless.p3x_real_neg_one_lt_one
#print axioms LocalStar.Rootless.p3xUnitSign
#print axioms LocalStar.Rootless.p3x_unit_sign_injective
#print axioms LocalStar.Rootless.p3x_unit_sign_spec
#print axioms LocalStar.Rootless.p3xRepBit
#print axioms LocalStar.Rootless.p3x_rep_bit_spec
#print axioms LocalStar.Rootless.p3x_unit_bit_unique
#print axioms LocalStar.Rootless.p3xUnitBitData
#print axioms LocalStar.Rootless.p3xUnitBit
#print axioms LocalStar.Rootless.p3x_unit_bit_read
#print axioms LocalStar.Rootless.p3x_sq_one_cases
