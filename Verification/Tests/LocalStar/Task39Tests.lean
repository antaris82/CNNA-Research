module

public import LocalStar.ResponseFullLieClassification

@[expose] public section

/-!
# Task 39 — kernel-checked controls for the root-retained response Lie algebra

Instances at `b = four` (the classification target) and the edge arities `b = one`, `b = two`;
the subfamily independence controls (four `R_i`; ten `R_i`, `C_ij`; all sixteen) obtained from the
universally proved independence theorem `gen16_independent` (they are consequences of the proved
classification, not separate experiments); the `respP` zero center row; and the existence of
non-`RespFam` members of the generated Lie algebra (`C_12` is not in the span of the responses).
The transport controls (`gl4_iso`, `comp_not_hom_four`, the unit `uDZ`) are in
`ResponseFullLieTransport`.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar.Task39Tests

open FullLie

/-! ## Phase A at `b = four` -/

theorem test_pair_four : pair (incVec q1) (incVec q1) = 𝟙 + 𝟙 ∧ pair (incVec q1) (incVec q2) = 𝟙 ∧
    pair (incVec q3) (incVec q4) = 𝟙 :=
  ⟨pair_incVec_self q1, pair_incVec_ne (by decide), pair_incVec_ne (by decide)⟩

theorem test_R_outer_four (u w : LV four) : respR (single q3) u w = incVec q3 u * incVec q3 w := by
  rw [respR_single]
  rfl

theorem test_C12_four (u w : LV four) :
    comm (respR (single q1)) (respR (single q2)) u w = eIJ q1 q2 u w + -eIJ q2 q1 u w :=
  cIJ_eq (by decide) u w

theorem test_D12_four (u w : LV four) :
    comm (respR (single q1)) (comm (respR (single q1)) (respR (single q2))) u w =
      (𝟙 + 𝟙) * (eIJ q1 q2 u w + eIJ q2 q1 u w + -eIJ q1 q1 u w) :=
  dIJ_eq (by decide) u w

theorem test_E_recover_four :
    eIJ q2 q4 = opSmul half (opAdd (opSmul half (dIJ q2 q4)) (opAdd (rI q2) (cIJ q2 q4))) ∧
    eIJ q4 q2 = opSmul half (opAdd (opSmul half (dIJ q2 q4)) (opAdd (rI q2) (opSmul (-𝟙) (cIJ q2 q4)))) :=
  ⟨eIJ_recover (by decide), eJI_recover (by decide)⟩

theorem test_leaf_certificate_four : eIJ q1 q2 (LV.leaf q1) (LV.leaf q2) = 𝟙 ∧
    eIJ q1 q2 (LV.leaf q2) (LV.leaf q1) = 𝟘 := by
  refine ⟨?_, ?_⟩
  · rw [eIJ_leaf_leaf, delta_self, delta_self, mul_one]
  · rw [eIJ_leaf_leaf, delta_ne _ (by decide : q2 ≠ q1), zero_mul]

theorem test_all16_in_lieGen (i j : Child four) : LieGen RespFam (eIJ i j) := eIJ_mem_respFam i j

/-! ## Phase B controls -/

theorem test_respP_center_row (A : Child four → Bool) (w : LV four) : respP A LV.center w = 𝟘 := by
  cases w <;> rfl

theorem test_respP_in_lieGen (A : Child four → Bool) : DoubleZero (respP A) ∧ LieGen RespFam (respP A) :=
  ⟨respP_doubleZero A, LieGen.base ⟨A, Or.inr rfl⟩⟩

/-- The generated Lie algebra is strictly larger than the span of the responses. -/
theorem test_not_span_four : LieGen RespFam (comm (respR (single q1)) (respR (single q2))) ∧
    ¬ LinSpan RespFam (comm (respR (single q1)) (respR (single q2))) :=
  resp_span_not_closed ⟨q1, single_self q1⟩ ⟨q2, single_self q2⟩ (fun e => by
    have h := congrFun e q2
    rw [single_self, single_ne (by decide : q2 ≠ q1)] at h
    exact Bool.noConfusion h)

/-- The center-retained operator with constant rows is not in the generated Lie algebra
(the all-ones operator has nonzero row sums). -/
theorem test_ones_not_member : ¬ LieGen RespFam (fun _ _ => (𝟙 : QStar) : Op four) := fun h => by
  have hr := ((lieGen_respFam_iff _).mp h).1 LV.center
  have e : sumV four (fun _ => (𝟙 : QStar)) = 𝟙 + (𝟘 + 𝟙 + 𝟙 + 𝟙 + 𝟙) := rfl
  rw [e] at hr
  exact natCast_succ_ne_zero (K := QStar) four hr

/-! ## Subfamily independence controls (consequences of `gen16_independent`) -/

/-- The four singleton responses are independent. -/
theorem test_indep_R (al : Child four → QStar)
    (h : ∀ k l, gcomb lt4B al (fun _ _ => 𝟘) (fun _ _ => 𝟘) (LV.leaf k) (LV.leaf l) = 𝟘) : ∀ i, al i = 𝟘 :=
  (gen16_independent al _ _ h).1

/-- The four `R_i` and the six `C_ij` (`i < j`) are independent. -/
theorem test_indep_RC (al : Child four → QStar) (be : Child four → Child four → QStar)
    (h : ∀ k l, gcomb lt4B al be (fun _ _ => 𝟘) (LV.leaf k) (LV.leaf l) = 𝟘) :
    (∀ i, al i = 𝟘) ∧ ∀ i j, Lt4 i j → be i j = 𝟘 :=
  let r := gen16_independent al be _ h
  ⟨r.1, fun i j hij => (r.2 i j hij).1⟩

/-! ## Edge arities -/

theorem test_b1 (X : Op TreeN.one) : LieGen RespFam X ↔ DoubleZero X := lieGen_respFam_iff X

theorem test_b1_singleton (X : Op TreeN.one) : LieGen SingFam X ↔ LieGen RespFam X :=
  lieGen_singFam_iff_respFam X

theorem test_b2 (X : Op TreeN.two) : LieGen RespFam X ↔ DoubleZero X := lieGen_respFam_iff X

end LocalStar.Task39Tests

end
