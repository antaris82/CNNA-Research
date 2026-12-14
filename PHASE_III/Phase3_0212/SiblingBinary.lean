import Phase3_0212.SiblingInteraction
-- CL-93 (claim 5f645412c86b41028a9129cc0377ecfb): accepted candidate SiblingBinary.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => ffEWSiblingDark
local notation "V" => ffMCSibV
local notation "L" => ffGapAdjacent

theorem ff_ew_sibling_binary_generator_dark_read (p : N)
    (i j : Child (r248Arity o)) (h : i ≠ j) :
    let l := L o
    let s := ffAngleEnergyQ l
    B p (W p o i) (ffEWSiblingGenBracket p o i j (W p o j)) =
      ofQ (s*s + -((l*l)*(l*l))) := by
  dsimp only
  have hg : ofQ (-inv (r249M o)) = -(𝟙 : F) := by
    rw [show r249M o = (𝟙 : QStar) from natCast_one, inv_one, ofQ_neg, ofQ_one]
  rw [ff_ew_sibling_gen_bracket_actual p o i j h]
  simp only [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
    ff_ew_sibling_dark_visible_zero, mul_zero, zero_add]
  rw [ff_ew_sibling_dark_diag, ff_ew_sibling_dark_diag, ff_ew_sibling_dark_gram p o i j h, hg]
  simp only [ofQ_add, ofQ_neg, ofQ_mul]
  let a := PE.var o
  let b := PE.var TreeN.one
  have hc : polyCheck
    (-((b*(-PE.one))*b) + -(-((-(a*a*(-PE.one))*(-PE.one))*(-(a*a*(-PE.one))))))
    (b*b + -((a*a)*(a*a))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [ofQ (L o),ofQ (ffAngleEnergyQ (L o))]) hc

private theorem ff_ew_sibling_binary_generator_dark_read_pos :
    let l := L o
    let s := ffAngleEnergyQ l
    (𝟘 : QStar) < s*s + -((l*l)*(l*l)) := by
  dsimp only
  let r := inv (r249P o)
  let a := L o
  have hp : r249P o = (𝟙 : QStar) + 𝟙 := by
    change natCast (TreeN.one + TreeN.one) = _
    rw [natCast_add, natCast_one]
  have hP : (𝟙 : QStar) < r249P o := by
    rw [hp]
    exact lt_add_of_pos_right (x := (𝟙 : QStar)) zero_lt_one
  have hPp : (𝟘 : QStar) < r249P o := lt_trans zero_lt_one hP
  have hr : (𝟘 : QStar) < r := inv_pos hPp
  have hunit : r * r249P o = 𝟙 := inv_mul_cancel' (LocalStar.ne_zero_of_pos hPp)
  have hr1 : r < (𝟙 : QStar) := by
    have hh := mul_lt_mul_of_pos_left hr hP
    rwa [mul_one, hunit] at hh
  have ha : a = (r*r)*r := by
    change L o = _
    rw [ff_foil_adjacent_native_lambda, show r249M o = (𝟙 : QStar) from natCast_one, one_mul]
  have hap : (𝟘 : QStar) < a := ha.symm ▸ mul_pos (mul_pos hr hr) hr
  have hs : a * r249P o < (𝟙 : QStar) := by
    rw [ha, mul_assoc (r*r), hunit, mul_one]
    have hh := mul_lt_mul_of_pos_left hr hr1
    rw [mul_one] at hh
    exact lt_trans hh hr1
  have hh : (𝟘 : QStar) < 𝟙 + -(a * r249P o) := by
    have he := add_lt_add_right (-(a*r249P o)) hs
    rwa [add_neg_cancel] at he
  have hfactor : ffAngleEnergyQ a * ffAngleEnergyQ a + -((a*a)*(a*a)) =
      (a*a) * (𝟙 + -(a * r249P o)) := by
    rw [hp, ffAngleEnergyQ]
    let t := PE.var o
    have hcert : polyCheck
      (((PE.one + -t)*t)*((PE.one + -t)*t) + -((t*t)*(t*t)))
      ((t*t)*(PE.one + -(t*(PE.one+PE.one)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a]) hcert
  change (𝟘 : QStar) < ffAngleEnergyQ a * ffAngleEnergyQ a + -((a*a)*(a*a))
  rw [hfactor]
  exact mul_pos (mul_pos hap hap) hh

theorem ff_ew_sibling_binary_generator_not_commute_on_dark (p : N)
    (i j : Child (r248Arity o)) (h : i ≠ j) :
    ffEWSiblingGenBracket p o i j (W p o j) ≠ Z p := by
  intro hz
  have hh := ff_ew_sibling_binary_generator_dark_read p i j h
  dsimp only at hh
  rw [hz, omegaHaarCompletion_pair_zero_right] at hh
  exact LocalStar.ne_zero_of_pos ff_ew_sibling_binary_generator_dark_read_pos
    (ofQ_injective (hh.symm.trans ofQ_zero.symm))


end LocalStar.Rootless
