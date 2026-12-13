module

public import LocalStar.ResponseLorentzB13GenesisNormalizationLimits
public import LocalStar.HistoryDuality
public import LocalStar.ZornHistory

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

theorem b20_stage1_ordSel : ordSel [q1] = b15Stage1 := by
  funext i
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

theorem b20_stage2_ordSel : ordSel [q2, q1] = b15Stage2 := by
  funext i
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

theorem b20_stage3_ordSel : ordSel [q3, q2, q1] = b15Stage3 := by
  funext i
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

theorem b20_stage4_ordSel : ordSel Zorn.ordId = b15Stage4 := by
  funext i
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

theorem b20_canonical_history_stages (v : Word (Child four)) :
    (ordHist v Zorn.ordId).stages =
      [b15Stage4, b15Stage3, b15Stage2, b15Stage1, emptySel] := by
  change [ordSel Zorn.ordId, ordSel [q3, q2, q1],
    ordSel [q2, q1], ordSel [q1], emptySel] =
    [b15Stage4, b15Stage3, b15Stage2, b15Stage1, emptySel]
  rw [b20_stage4_ordSel, b20_stage3_ordSel,
    b20_stage2_ordSel, b20_stage1_ordSel]

theorem b20_stage2_pair : b15Stage2 = pairSel q1 q2 := by
  funext i
  rcases four_cases i with hi | hi | hi | hi <;> subst i <;> rfl

def b20FirstComplex : COp four :=
  comp (comm (respR b15Stage2) (respR b15Stage1))

theorem b20_first_complex_eq_histJ : b20FirstComplex = histJ q1 q2 := by
  unfold b20FirstComplex histJ
  rw [b20_stage2_pair]
  rfl

theorem b20_first_complex_sq (x : CV four)
    (hx : ∀ l, l ≠ q1 → l ≠ q2 → x l = 𝟘) (l : Child four) :
    cact b20FirstComplex (cact b20FirstComplex x) l = -x l := by
  rw [b20_first_complex_eq_histJ]
  exact histJ_sq_ij (by decide) x hx l

theorem b20_first_complex_orient : b20FirstComplex q2 q1 = 𝟙 := by
  rw [b20_first_complex_eq_histJ]
  exact histJ_orient (by decide)

theorem b20_canonical_last_transition (v : Word (Child four)) :
    comm (LocalHistory.finalResp (ordHist v Zorn.ordId))
      (respR (ordSel [q3, q2, q1])) = b15LastTransition := by
  change comm (respR (ordSel Zorn.ordId))
    (respR (ordSel [q3, q2, q1])) = b15LastTransition
  rw [b20_stage4_ordSel, b20_stage3_ordSel]
  rfl

theorem b20_canonical_history_lorentz (v : Word (Child four)) :
    opMul
      (comm (LocalHistory.finalResp (ordHist v Zorn.ordId))
        (respR (ordSel [q3, q2, q1])))
      b12RawForm =
      opSmul b12gFour (singletonMixed q4) := by
  rw [b20_canonical_last_transition]
  exact b17_last_transition_lorentz

theorem b20_canonical_zorn_orientation :
    Zorn.histVol Zorn.ordId = 𝟙 :=
  (Zorn.static_response_no_orientation
    ([] : Word (Child four))).2.1

theorem b20_canonical_zorn_product (z w : Zorn.Z4) :
    Zorn.prodH Zorn.ordId z w = Zorn.zmul z w := by
  exact Zorn.prodH_even Zorn.ordId_mem (by decide +kernel) z w

theorem b20_canonical_zorn_norm (z w : Zorn.Z4) :
    Zorn.normZ (Zorn.prodH Zorn.ordId z w) =
      Zorn.normZ z * Zorn.normZ w := by
  rw [b20_canonical_zorn_product]
  exact Zorn.normZ_mul z w

end PLie
end LocalStar
