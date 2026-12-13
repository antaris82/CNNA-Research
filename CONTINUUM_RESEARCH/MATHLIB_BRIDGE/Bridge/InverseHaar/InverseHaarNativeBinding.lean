import Bridge.InverseHaar.InverseHaarDiagonal
import Bridge.NumberEvaluation
import Phase3_0091.SpectralCut
import Phase3_0095.HaarFullMatrix
-- CL-84 (claim 43878daddc4740f5ae69b397535fc9a8): accepted candidate InverseHaarNativeBinding.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.InverseHaarNativeBinding.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open CSR CRing TField ListOps LocalStar LocalStar.Rootless

namespace CNNAComparison.InverseHaar

noncomputable section

private theorem natCast_real (n : TreeN) :
    rationalValue (TField.natCast (K := QStar) n) = (count n : ℝ) := by
  induction n with
  | nil => change rationalValue (𝟘 : QStar) = ((0 : ℕ) : ℝ); simpa only [Nat.cast_zero] using rational_zero
  | cons u n ih =>
    cases u
    change rationalValue ((𝟙 : QStar) + TField.natCast n) = ((count n + 1 : ℕ) : ℝ)
    rw [rational_add, rational_one, ih, Nat.cast_add, Nat.cast_one, _root_.add_comm]

theorem native_level_count (q n : TreeN) :
    rationalValue (omegaWordLevelCount q n) = (count q : ℝ) ^ count n := by
  induction n with
  | nil =>
    change rationalValue (𝟙 : QStar) = (count q : ℝ) ^ (0 : ℕ)
    rw [rational_one, pow_zero]
  | cons u n ih =>
    change rationalValue ((TField.natCast q : QStar) * omegaWordLevelCount q n) =
      (count q : ℝ) ^ (count n + 1)
    rw [rational_mul, natCast_real, ih, pow_succ, _root_.mul_comm]

theorem native_rate (q n : TreeN) :
    rationalValue (omegaHaarEnergyRate q n) = eig (count q : ℝ) (count n) := by
  rw [omegaHaarEnergyRate, rational_mul, rational_add, rational_neg, rational_one,
    natCast_real, native_level_count, eig, sub_eq_add_neg]

theorem native_multiplicity (b n : TreeN) :
    rationalValue (r181HaarMultiplicity b n) = eig (count (TreeN.succ b) : ℝ) (count n) := by
  rw [r181HaarMultiplicity_rate, native_rate]

private theorem rational_inv_nonzero (x : QStar) (hx : x ≠ 𝟘) :
    rationalValue (TField.inv x) = (rationalValue x)⁻¹ := by
  have hn : rationalValue x ≠ 0 := fun h => hx (rational_injective (h.trans rational_zero.symm))
  have he := congrArg rationalValue (TField.mul_inv_cancel' hx)
  rw [rational_mul, rational_one] at he
  rw [← one_div]
  exact (eq_div_iff hn).mpr ((_root_.mul_comm _ _).trans he)

theorem native_inverse_rate (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    rationalValue (TField.inv (omegaHaarEnergyRate (TreeN.succ b) n)) =
      inverseValue (count (TreeN.succ b)) (count n) := by
  rw [rational_inv_nonzero _ (LocalStar.ne_zero_of_pos (r181HaarRate_pos b n hb)), native_rate, inverseValue]

theorem native_ball_inverse_trace (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    rationalValue (p3csHaarTrace b (Ground.ballL (TreeN.succ b) N) (p3csHaarInverseMatrix b)) =
      (count N : ℝ) + 1 := by
  rw [p3cs_haar_ball_trace_count b N hb, natCast_real]
  change ((count N + 1 : ℕ) : ℝ) = _
  rw [Nat.cast_add, Nat.cast_one]

theorem native_square_prefix (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    (count b : ℝ) * ((count b : ℝ) * rationalValue (p3coTraceTwo b N)) =
      (count (TreeN.succ b) : ℝ) * (1 - ((count (TreeN.succ b) : ℝ) ^ count N)⁻¹) := by
  have h := congrArg rationalValue (p3co_trace_two_closed b N hb)
  have hw : omegaWordLevelCount (TreeN.succ b) N ≠ 𝟘 :=
    LocalStar.ne_zero_of_pos (omegaCylinderLevelCount_pos _ _ (TOField.natCast_pos (TreeN.zero_lt_succ _)))
  rw [rational_mul, rational_mul, rational_mul, natCast_real,
    rational_add, rational_one, rational_neg, omegaSectorCylinderWeight,
    rational_inv_nonzero _ hw, native_level_count] at h
  simpa only [natCast_real, sub_eq_add_neg] using h

theorem native_finite_cutoff (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (L : List TreeN) (a : TreeN → QStar) (ha : ∀ k, InL k L → (𝟘 : QStar) ≤ a k) :
    eig (count (TreeN.succ b) : ℝ) (count N) * rationalValue (sumL L a) ≤
      rationalValue (sumL L (fun k => omegaHaarEnergyRate (TreeN.succ b) (N + k) * a k)) := by
  have h := (rational_le _ _).mp (p3co_spectral_tail_bound b N hb L a ha)
  rwa [rational_mul, native_rate] at h

end

end CNNAComparison.InverseHaar
