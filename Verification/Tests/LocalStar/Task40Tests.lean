module

public import LocalStar.ResponsePLieTransport
public import LocalStar.ResponseFullLieClassification

@[expose] public section

/-!
# Task 40 — kernel-checked controls for the P-only response Lie algebra

Instances at `b = four` (the classification target) and inexpensive controls at `b = 0, 1, 2`.
The rank 6 / 3 / 9 statements are consequences of the universally proved independence theorem
`comb9_independent` (not of a numerical rank computation).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace Task40Tests

open PLie Zorn

/-- Real `respP` singleton is zero, real `respR` singleton is not (center entry `1`). -/
theorem singleton_contrast :
    respP (single q1) = opZero ∧ respR (single q1) LV.center LV.center = 𝟙 :=
  ⟨respP_single_zero q1, card_single_one q1⟩

/-- `P_∅ = 0`. -/
theorem empty_zero : respP (fun _ : Child four => false) = opZero := respP_empty_zero

/-- A pair response: entries `½`, `−½`, zero center row and column. -/
theorem pair_entries :
    P12 (LV.leaf q1) (LV.leaf q1) = hf ∧ P12 (LV.leaf q1) (LV.leaf q2) = -hf ∧
    (∀ u, P12 LV.center u = 𝟘) ∧ (∀ u, P12 u LV.center = 𝟘) ∧ card (K := QStar) four (pairSel q1 q2) = 𝟙 + 𝟙 :=
  ⟨pP_diag q12, pP_offdiag q12, (pP_pCarrier q1 q2).2.1, (pP_pCarrier q1 q2).2.2, card_pairSel q12⟩

/-- A nonzero first commutator with its exact entries. -/
theorem first_commutator :
    C1 (LV.leaf q2) (LV.leaf q3) = hf * hf ∧ C1 (LV.leaf q1) (LV.leaf q3) = -(hf * hf) ∧
    C1 (LV.leaf q2) (LV.leaf q3) ≠ 𝟘 :=
  ⟨C1_entries.1, C1_entries.2.2.1, C1_ne_zero⟩

/-- The three commutators are independent (rank 3). -/
theorem three_commutators_independent (d1 d2 d3 : QStar)
    (h : ∀ u w, comb9 ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, d1, d2, d3⟩ u w = 𝟘) : d1 = 𝟘 ∧ d2 = 𝟘 ∧ d3 = 𝟘 :=
  let r := comb9_independent _ h
  ⟨r.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩

/-- The six pair responses are independent (rank 6). -/
theorem six_pairs_independent (c12 c13 c14 c23 c24 c34 : QStar)
    (h : ∀ u w, comb9 ⟨c12, c13, c14, c23, c24, c34, 𝟘, 𝟘, 𝟘⟩ u w = 𝟘) :
    c12 = 𝟘 ∧ c13 = 𝟘 ∧ c14 = 𝟘 ∧ c23 = 𝟘 ∧ c24 = 𝟘 ∧ c34 = 𝟘 :=
  let r := comb9_independent _ h
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1⟩

/-- The center-zero invariant survives a second bracket. -/
theorem nested_bracket_center_zero :
    LieGen PFam (comm C1 C2) ∧ CenterZero (comm C1 C2) := by
  have h : LieGen PFam (comm C1 C2) :=
    LieGen.br (gen9_lieGen (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (gen9_lieGen (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  exact ⟨h, (lieGen_pFam_pCarrier h).2⟩

/-- Linear span (symmetric, six dimensional) versus generated Lie algebra (nine dimensional). -/
theorem span_vs_lie : LieGen PFam C1 ∧ ¬ LinSpan PFam C1 := C1_lieGen_not_linSpan

/-- Strict inclusion control through the original `respR`. -/
theorem strict_control :
    LieGen RespFam (respR (single q1)) ∧ ¬ LieGen PFam (respR (single q1)) := by
  refine ⟨FullLie.rI_mem_respFam q1, fun h => ?_⟩
  have hc := (lieGen_pFam_pCarrier h).2.1 LV.center
  rw [show respR (single q1) LV.center LV.center = 𝟙 from card_single_one q1] at hc
  exact zero_ne_one hc.symm

/-- The P-only unit is idempotent and differs from the Task-39 algebra's unit behaviour. -/
theorem unit_control :
    opMul Pfull Pfull = Pfull ∧ opMul Pfull (respR (single q1)) ≠ respR (single q1) :=
  ⟨pFull_idem, pFull_not_unit_doubleZero.2.2.2.2⟩

/-- Projection gate: zero defect for actual pair responses versus the nonzero Task-38 defect. -/
theorem projection_gate :
    HistLie.defectL (comp P12) (comp P13) = zeroL ∧
    HistLie.defectL (histJ q1 q2) (histJ q1 q3) ≠ zeroL :=
  ⟨defect_pCarrier (pP_pCarrier _ _) (pP_pCarrier _ _), HistLie.hist_defect_ne⟩

/-- The skew image is proper: `PhiT P₁₂` is not skew-adjoint. -/
theorem skew_image_proper : ¬ SkewT (PhiT P12) := P12_not_skewT

/-- `b = 0`: the one-vertex carrier is commutative. -/
theorem arity_zero_control (X Y : Op TreeN.zero) (u w : LV TreeN.zero) : comm X Y u w = 𝟘 :=
  comm_zero_arity X Y u w

/-- `b = 1`: the only nonempty selection is a singleton; its center-eliminated response vanishes. -/
theorem arity_one_control (c : Child TreeN.one) : respP (single c) = opZero := respP_single_zero c

/-- `b = 2`: the pair response is `½ (e₁ − e₂)(e₁ − e₂)ᵀ`. -/
theorem arity_two_control :
    pP (Child.first (TreeN.zero_lt_succ TreeN.one) : Child TreeN.two) (Child.second (TreeN.lt_succ_self TreeN.one)) =
      opSmul hf (outer (uv (Child.first (TreeN.zero_lt_succ TreeN.one)) (Child.second (TreeN.lt_succ_self TreeN.one)))
        (uv (Child.first (TreeN.zero_lt_succ TreeN.one)) (Child.second (TreeN.lt_succ_self TreeN.one)))) :=
  pP_eq (Child.first_ne_second _ _)

end Task40Tests
end LocalStar

end
