import Bridge.NumberEvaluation
import Phase3_0202.FoilMultiChannelSpectrum
import Mathlib.Analysis.Real.Sqrt
-- CL-95 (claim 1fcb5aa780774077b5c8e3ccafc98b91): accepted candidate SiblingSpectrumEvaluation.lean, body verbatim; integrated as comparison module Bridge.SiblingBeat.SiblingSpectrumEvaluation.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TreeR LocalStar.Rootless CNNAComparison
namespace CNNA.FoilClassical

noncomputable section

private theorem ewBeat_rat_nat (n : TreeN) :
    rationalValue (TField.natCast (K := QStar) n) = (count n:ℝ) := by
  induction n with
  | nil =>
    change rationalValue (𝟘 : QStar) = ((0:ℕ):ℝ)
    simpa only [Nat.cast_zero] using rational_zero
  | cons u n ih =>
    cases u
    change rationalValue ((𝟙 : QStar) + TField.natCast n) = ((count n+1:ℕ):ℝ)
    rw [rational_add,rational_one,ih]
    push_cast
    ring

private theorem ewBeat_rat_inv (x : QStar) (hx : x ≠ 𝟘) :
    rationalValue (TField.inv x) = (rationalValue x)⁻¹ := by
  have hn : rationalValue x ≠ 0 := fun h => hx (rational_injective (h.trans rational_zero.symm))
  have he := congrArg rationalValue (TField.mul_inv_cancel' hx)
  rw [rational_mul,rational_one] at he
  rw [← one_div]
  exact (eq_div_iff hn).mpr ((_root_.mul_comm _ _).trans he)

theorem ff_ew_sibling_eval_eigenvalues (k : TreeN) (L : List (Child (r248Arity k))) :
    let P : ℝ := count (r248Arity k)
    let r : ℝ := count (Word.depth L)
    rationalValue (inv (r249P k) * inv (r249P k)) = 1/P^2 ∧
    rationalValue (((inv (r249P k)*inv (r249P k))*inv (r249P k)) *
      (r249P k + -natCast (K := QStar) (Word.depth L))) = (P-r)/P^3 := by
  dsimp only
  have h : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
  have he : rationalValue (r249P k) = count (r248Arity k) := ewBeat_rat_nat _
  have hi := ewBeat_rat_inv _ h
  rw [he] at hi
  constructor
  · rw [rational_mul,hi]
    rw [one_div, ← inv_pow]
    ring
  · rw [rational_mul,rational_mul,rational_mul,hi,rational_add,rational_neg,he,ewBeat_rat_nat]
    rw [div_eq_mul_inv,← inv_pow]
    ring

theorem ff_ew_sibling_eval_roots (k : TreeN) (L : List (Child (r248Arity k)))
    (hp : (0 : ℝ) < count (r248Arity k)) :
    let P : ℝ := count (r248Arity k)
    let r : ℝ := count (Word.depth L)
    Real.sqrt (rationalValue (inv (r249P k) * inv (r249P k))) = 1/P ∧
    Real.sqrt (rationalValue (((inv (r249P k)*inv (r249P k))*inv (r249P k)) *
      (r249P k + -natCast (K := QStar) (Word.depth L)))) = Real.sqrt (1-r/P)/P := by
  dsimp only
  obtain ⟨hc,he⟩ := ff_ew_sibling_eval_eigenvalues k L
  let P : ℝ := count (r248Arity k)
  let r : ℝ := count (Word.depth L)
  have hp' : 0 < P := hp
  have hP : P ≠ 0 := hp'.ne'
  constructor
  · rw [hc]
    change Real.sqrt (1/P^2) = 1/P
    rw [show (1:ℝ)/P^2 = (1/P)^2 by ring,Real.sqrt_sq (by positivity)]
  · rw [he]
    change Real.sqrt ((P-r)/P^3) = Real.sqrt (1-r/P)/P
    rw [show (P-r)/P^3 = (1-r/P)/P^2 by field_simp [hP],
      Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hp'.le]

end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.ff_ew_sibling_eval_eigenvalues
#print axioms CNNA.FoilClassical.ff_ew_sibling_eval_roots
