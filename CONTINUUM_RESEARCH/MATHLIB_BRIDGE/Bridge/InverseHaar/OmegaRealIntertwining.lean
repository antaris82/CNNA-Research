import Bridge.InverseHaar.OmegaRealOperator
import Rootless_Global.G452HaarLevelMultiplier
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaRealIntertwining.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaRealIntertwining.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators

namespace CNNAComparison.InverseHaar

open LocalStar LocalStar.Rootless LocalStar.Energy

noncomputable section

def p96LevelInv (b : TreeN) : TreeN → QStar
  | [] => CSR.zero
  | _::u => TField.inv (omegaHaarEnergyRate (p96Q b) u)

theorem p96_level_inv_square (b n : TreeN) : p96LevelInv b n * p96LevelInv b n ≤ CSR.one := by
  apply (rational_le _ _).mpr
  rw [rational_mul,rational_one]
  cases n with
  | nil => change rationalValue (CSR.zero : QStar) * rationalValue (CSR.zero : QStar) ≤ 1; rw [rational_zero,zero_mul]; norm_num
  | cons c n =>
    change rationalValue (TField.inv (omegaHaarEnergyRate (p96Q b) n)) *
      rationalValue (TField.inv (omegaHaarEnergyRate (p96Q b) n)) ≤ 1
    rw [native_inverse_rate _ _ (TreeN.zero_lt_succ _)]
    have hq : 1 < count (p96Q b) := by change 1 < count b + 1 + 1; omega
    have hu : inverseValue (count (p96Q b)) (count n) ≤ 1 := by
      refine (inverseValue_antitone hq (Nat.zero_le _)).trans ?_
      rw [inverseValue,eig,pow_zero,mul_one]
      apply inv_le_one_of_one_le₀
      have hh : (2 : ℝ) ≤ (count (p96Q b) : ℝ) := by exact_mod_cast hq
      linarith
    nlinarith [inverseValue_pos hq (count n)]

theorem p96_native_level_inverse_eq (b : TreeN) (p : p96Core b) :
    FinPot.Eqv (omegaHaarLevelMultiplier (p96LevelInv b) p.val) (p96CoreInverse b p).val := by
  intro w
  cases w with
  | nil =>
    change (CSR.zero : QStar) * p.val.fn [] = TField.inv (CSR.zero : QStar) * p.val.fn []
    rw [p.property.2,CSR.mul_zero,CSR.mul_zero]
  | cons c u => rfl

theorem p96_native_completed_inverse_embed (b : TreeN) (p : p96Core b)
    (hq : (CSR.zero : QStar) < TField.natCast (p96Q b)) :
    omegaHaarCompletedMultiplier hq (p96LevelInv b) (p96_level_inv_square b)
      (Energy.embed (omegaHaarWeightedForm _ hq) p.val) =
        Energy.embed (omegaHaarWeightedForm _ hq) (p96CoreInverse b p).val := by
  rw [omegaHaarCompletedMultiplier_embed]
  have h := p96_native_level_inverse_eq b p
  apply (cls_eq_iff _ _).mpr
  intro k
  refine ⟨TreeN.zero,fun n _ => ?_⟩
  change (omegaHaarWeightedForm _ hq).sq
    ((omegaHaarLevelMultiplier (p96LevelInv b) p.val).sub (p96CoreInverse b p).val) ≤ _
  have hh : FinPot.Eqv ((omegaHaarLevelMultiplier (p96LevelInv b) p.val).sub (p96CoreInverse b p).val)
      ((p96CoreInverse b p).val.sub (p96CoreInverse b p).val) := fun w => congrArg (fun a : QStar => a + -((p96CoreInverse b p).val.fn w)) (h w)
  rw [(omegaHaarWeightedForm _ hq).sq_congr hh,
    (omegaHaarWeightedForm _ hq).sq_sub_self]
  exact epsq_nonneg k

private theorem p96_pivot_inverse_eigen (b : TreeN) (u : p96Word b) (j : Child (TreeN.succ b)) :
    p96Inverse b (p96PivotH b u j) =
      inverseValue (count (p96Q b)) (count (Word.depth u)) • p96PivotH b u j := by
  apply Subtype.ext
  ext w
  change p96WordInv b w * p96RealMassEmbed _ (p3coContrastMode _ u j) w =
    inverseValue _ (count (Word.depth u)) * p96RealMassEmbed _ (p3coContrastMode _ u j) w
  cases w with
  | nil =>
    rw [p96_real_embed_apply,p96MassCoeff,p96_pivot_root_zero,rational_zero,mul_zero,mul_zero,mul_zero]
  | cons c v =>
    by_cases h : v = u
    · subst v
      rfl
    · rw [p96_real_embed_apply,p96MassCoeff,p3cp_contrast_value]
      have hz : omegaHaarBlockValue u (p3coContrastAmplitude (TreeN.succ b) j) (c::v) = CSR.zero := by
        change (if v = u then _ else _) = _
        exact ite_eq_right h
      rw [hz,rational_zero,mul_zero,mul_zero,mul_zero]

theorem p96_fibre_inverse_eigen (b : TreeN) (u : p96Word b) (x : p96H b) (hx : x ∈ p96HaarFibre b u) :
    p96Inverse b x = inverseValue (count (p96Q b)) (count (Word.depth u)) • x := by
  let L : p96H b →ₗ[ℝ] p96H b := (p96Inverse b).toLinearMap -
    inverseValue (count (p96Q b)) (count (Word.depth u)) • LinearMap.id
  have hs : p96HaarFibre b u ≤ L.ker := by
    apply Submodule.span_le.2
    rintro _ ⟨j,rfl⟩
    change p96Inverse b (p96PivotH b u j) - inverseValue (count (p96Q b)) (count (Word.depth u)) • p96PivotH b u j = 0
    exact sub_eq_zero.mpr (p96_pivot_inverse_eigen b u j)
  exact sub_eq_zero.mp (hs hx)

theorem p96_actual_inverse_eigen (b : TreeN) (i : p96ModeIndex b) :
    p96Inverse b (p96ActualHilbertBasis b i) =
      inverseValue (count (p96Q b)) (count (Word.depth i.1)) • p96ActualHilbertBasis b i := by
  let : CompleteSpace (p96H b) := isClosed_closure.completeSpace_coe
  have hc : p96ActualHilbertBasis b i = p96ONVector b i := congrFun (HilbertBasis.coe_mk _ _) i
  rw [hc]
  exact p96_fibre_inverse_eigen b i.1 _ (p96FibreONB b i.1 i.2).property

theorem p96_actual_energy_eigen (b : TreeN) (i : p96ModeIndex b) :
    p96EnergyGraph b (p96ActualHilbertBasis b i)
      (eig (count (p96Q b) : ℝ) (count (Word.depth i.1)) • p96ActualHilbertBasis b i) := by
  apply (p96_energy_graph_iff_inverse b _ _).mpr
  have hq : (1 : ℝ) < (count (p96Q b) : ℝ) := by
    exact_mod_cast (show 1 < count (p96Q b) by change 1 < count b + 1 + 1; omega)
  rw [map_smul,p96_actual_inverse_eigen,smul_smul,inverseValue,mul_inv_cancel₀ (ne_of_gt (eig_pos hq _)),one_smul]

end

end CNNAComparison.InverseHaar
