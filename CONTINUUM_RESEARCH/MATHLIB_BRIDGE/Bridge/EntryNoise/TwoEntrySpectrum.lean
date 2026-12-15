import Phase3_0154.ExteriorTwoLetterEntry
import Bridge.RealEvaluation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- CL-46 (claim a7b0756568ea4f2ea4b98bd5d10ad2b8): accepted candidate TwoEntrySpectrum.lean, body verbatim; integrated as comparison module Bridge.EntryNoise.TwoEntrySpectrum.
-- No import line was renamed; all other lines are unchanged.

open CSR CRing TField TreeR
open LocalStar.Rootless
namespace CNNAComparison.EntryNoise

local notation "twoQ" => (𝟙+𝟙 : QStar)
local notation "sixQ" => ((twoQ+𝟙)*twoQ)
local notation "nQ" => (((sixQ*twoQ)*twoQ)+ -(𝟙+(twoQ*twoQ)))

theorem evaluated_read (o : OmegaNode TreeN.zero) (a b : TreeRStar) :
    let z := p3exRunCuts o (ffEnterTwo o) (ffEnterPacket o a b)
    realValue (ffLeftEntryRead o z) = 19 * realValue a + realValue b ∧
    realValue (ffRightEntryRead o z) = 19 * realValue b + realValue a := by
    have hn : rationalValue nQ = (19 : ℝ) := by
      norm_num only [rational_add, rational_mul, rational_neg, rational_one]
    obtain ⟨hl,hr⟩ := ff_two_entry_reads o a b
    change ffLeftEntryRead o _ = _ at hl
    change ffRightEntryRead o _ = _ at hr
    dsimp only
    rw [hl, hr, real_add, real_add, real_mul, real_mul, real_ofQ, hn, mul_comm (realValue a),
      mul_comm (realValue b)]
    exact ⟨rfl,rfl⟩

def eSq (x y : ℝ) : ℝ := x^2 + y^2

theorem spectral_extrema (x y : ℝ) :
    18^2 * eSq x y ≤ eSq (19*x+y) (19*y+x) ∧
    eSq (19*x+y) (19*y+x) ≤ 20^2 * eSq x y := by
    unfold eSq
    constructor
    · nlinarith only [sq_nonneg (x+y)]
    · nlinarith only [sq_nonneg (x-y)]

theorem spectral_witnesses :
    eSq (19*1 + -1) (19*(-1)+1) = 18^2 * eSq 1 (-1) ∧
    eSq (19*1+1) (19*1+1) = 20^2 * eSq 1 1 ∧
    (20 : ℝ)/18 = 10/9 := by
    norm_num [eSq]

theorem inverse_formula (a b : ℝ) :
    (19*(19*a+b)-(19*b+a))/360 = a ∧
    (19*(19*b+a)-(19*a+b))/360 = b := by
    constructor <;> ring

theorem inverse_inf_bound (u v : ℝ) :
    max |(19*u-v)/360| |(19*v-u)/360| ≤ max |u| |v| / 18 := by
    rw [max_le_iff]
    have absrow (a b : ℝ) :
        |(19*a-b)/360| ≤ (19*|a| + |b|)/360 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 360)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      calc
        |19*a-b| ≤ |19*a|+|b| := by
          rw [sub_eq_add_neg, ← abs_neg b]
          exact abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19)]
    constructor
    · exact (absrow u v).trans (by
        linarith only [le_max_left |u| |v|, le_max_right |u| |v|])
    · exact (absrow v u).trans (by
        linarith only [le_max_left |u| |v|, le_max_right |u| |v|])

theorem inverse_inf_witness :
    max |(19*(1:ℝ)-(-1))/360| |(19*(-1:ℝ)-1)/360| = 1/18 := by
    norm_num [max_def]

#print axioms evaluated_read
#print axioms spectral_extrema
#print axioms spectral_witnesses
#print axioms inverse_formula
#print axioms inverse_inf_bound
#print axioms inverse_inf_witness

end CNNAComparison.EntryNoise
