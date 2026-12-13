import ConsolidatedR51.CyclicCliffordActionFiber

open CSR CRing TField TOField FinSum

namespace LocalStar.Cliff

private theorem r53_neg_lift_second_eq_pos : nupow n2 = upow n2 := by
  rw [nupow_2, upow_2]

private theorem r53_neg_lift_fourth_eq_pos : nupow n4 = upow n4 := by
  rw [nupow_4, upow_4]

private theorem r53_neg_lift_first_ne_one : nupow n1 ≠ LS.one := by
  intro h
  have h2 : nupow n2 = LS.one := by
    change LS.mul (nupow n1) (LS.neg uS) = LS.one
    rw [h, ← nupow_1, h]
    exact one_cmul _ _ _ _ _
  have hp := upow_ne_one.2.1
  exact hp ((r53_neg_lift_second_eq_pos).symm.trans h2)

private theorem r53_neg_lift_third_ne_one : nupow n3 ≠ LS.one := by
  intro h
  have h4 : nupow n4 = nupow n1 := by
    change LS.mul (nupow n3) (LS.neg uS) = nupow n1
    rw [h, nupow_1]
    exact one_cmul _ _ _ _ _
  have h5 : nupow n5 = nupow n2 := by
    change LS.mul (nupow n4) (LS.neg uS) =
      LS.mul (nupow n1) (LS.neg uS)
    rw [h4]
  have h2 : upow n2 = LS.one :=
    (r53_neg_lift_second_eq_pos).symm.trans (h5.symm.trans nupow_five)
  exact upow_ne_one.2.1 h2

theorem r53_neg_lift_exact_order_five :
    nupow n5 = LS.one ∧
      nupow n1 ≠ LS.one ∧ nupow n2 ≠ LS.one ∧
      nupow n3 ≠ LS.one ∧ nupow n4 ≠ LS.one := by
  refine ⟨nupow_five, r53_neg_lift_first_ne_one, ?_,
    r53_neg_lift_third_ne_one, ?_⟩
  · intro h
    exact upow_ne_one.2.1 ((r53_neg_lift_second_eq_pos).symm.trans h)
  · intro h
    exact upow_ne_one.2.2.2.1 ((r53_neg_lift_fourth_eq_pos).symm.trans h)

end LocalStar.Cliff

#print axioms LocalStar.Cliff.r53_neg_lift_exact_order_five
