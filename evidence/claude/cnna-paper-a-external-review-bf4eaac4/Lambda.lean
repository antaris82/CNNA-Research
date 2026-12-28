import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_PathSupport
open CSR CRing TField TOField LocalStar.Rootless
local notation "C" => (natCast : TreeN → QStar)
/-- Claude, check lemma: for q = 2, r = 3 and one child step the native angle value is λ = 1/8. -/
theorem lambda_two_three_one : r249Lambda TreeN.zero TreeN.one TreeN.one = (eps (TreeN.succ TreeN.two) : QStar) := by
  have h32 : C (TreeN.succ TreeN.two) + -C TreeN.two = 𝟙 := by
    rw [show C (TreeN.succ TreeN.two) = 𝟙 + C TreeN.two from rfl, add_sub_cancel_right]
  change ((_ * 𝟘 + 𝟙) * ((inv (C TreeN.two) * inv (C TreeN.two)) *
    (C TreeN.one * ((C (TreeN.succ TreeN.two) + -C TreeN.two) * inv (C TreeN.two)))) : QStar) =
    inv (C TreeN.two) * (inv (C TreeN.two) * (inv (C TreeN.two) * 𝟙))
  rw [h32, natCast_one, mul_zero, zero_add, one_mul, one_mul, one_mul, mul_one, mul_assoc]
#print axioms lambda_two_three_one
