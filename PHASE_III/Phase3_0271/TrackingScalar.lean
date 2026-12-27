import Phase3_0271.WindowGate

/-!
Draft by the reviewer (Claude), offered to the author for adoption and to a
third party for verification.  Scalar tracking bounds for the release fraction
of a fresh element at ANY fixed gain.

`yield z` is the lamp weight of a fresh element after one contact with clamped
control `z`:  response z * (2 - response z).

With excess x = Y - (M+1)P, price P and gain K these two bounds give, for the
updated tally M' = M + yield (K*x):

  x ≤ P            ⟹  Y - (M'+1) P ≤ 0      (`yield_covers`)
  0 ≤ P + x        ⟹  0 ≤ Y - M' P          (`yield_within`)

so 0 ≤ Y - M P ≤ P is preserved by a contact whenever the input added before
the next contact is at most P.  No margin hypothesis and no horizon occur.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperEWindow
local notation "F" => TreeR QStar

def yield (z : F) : F := response z * ((𝟙+𝟙) + -response z)

theorem slack (z : F) : (𝟘:F) ≤ 𝟙 + -response z := by
  have h := TreeR.add_le_add_right (-response z) (response_hi z)
  rwa [add_neg_cancel] at h

theorem second_slack (z : F) : (𝟘:F) ≤ (𝟙+𝟙) + -response z := by
  have h := TreeR.add_le_add_left (𝟙:F) (slack z)
  rw [add_zero,← add_assoc] at h
  exact TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) h

theorem response_le_yield (z : F) : response z ≤ yield z := by
  have h := TreeR.add_le_add_left (𝟙:F) (slack z)
  rw [add_zero,← add_assoc] at h
  have t := TreeR.mul_le_mul_of_nonneg_left (response_lo z) h
  rwa [mul_one] at t

theorem yield_nonneg (z : F) : (𝟘:F) ≤ yield z :=
  TreeR.le_trans (response_lo z) (response_le_yield z)

theorem yield_le_one (z : F) : yield z ≤ 𝟙 := by
  have t := TreeR.mul_le_mul_of_nonneg_left (slack z) (response_hi z)
  rw [mul_one,mul_comm] at t
  have w := TreeR.add_le_add_left (response z) t
  rw [add_left_comm,add_neg_cancel,add_zero] at w
  have e : yield z = response z + response z * (𝟙 + -response z) := by
    rw [yield,add_assoc,left_distrib,mul_one]
  rw [e]
  exact w

theorem yield_zero {z : F} (h : z ≤ 𝟘) : yield z = 𝟘 := by
  rw [yield,response_zero h,zero_mul]

theorem yield_one {z : F} (h : 𝟙 ≤ z) : yield z = 𝟙 := by
  rw [yield,response_one h,one_mul,add_assoc,add_neg_cancel,add_zero]

/-- Upper tracking bound: the released weight covers the excess. -/
theorem yield_covers {K P x : F} (hk : 𝟘 ≤ K) (hp : 𝟘 ≤ P) (hg : 𝟙 ≤ K*P) (hx : x ≤ P) :
    x ≤ yield (K*x) * P := by
  apply TreeR.le_of_not_lt
  intro h
  have h₁ : response (K*x) * P ≤ yield (K*x) * P := by
    have t := TreeR.mul_le_mul_of_nonneg_left hp (response_le_yield (K*x))
    rwa [mul_comm P,mul_comm P] at t
  have h₂ : response (K*x) * P < x := TreeR.lt_of_le_of_lt h₁ h
  have hx0 : (𝟘:F) < x := by
    have t := TreeR.mul_le_mul_of_nonneg_left hp (response_lo (K*x))
    rw [mul_zero,mul_comm] at t
    exact TreeR.lt_of_le_of_lt t h₂
  have hz1 : K*x ≤ 𝟙 := by
    apply TreeR.le_of_not_lt
    intro hl
    rw [response_one (TreeR.le_of_lt hl),one_mul] at h₂
    exact TreeR.not_lt_of_le hx h₂
  have hz0 : (𝟘:F) ≤ K*x := by
    have t := TreeR.mul_le_mul_of_nonneg_left hk (TreeR.le_of_lt hx0)
    rwa [mul_zero] at t
  have hf : response (K*x) = K*x := r84C_clampR_fixed 𝟙 TOField.zero_le_one (K*x) hz0 hz1
  rw [hf] at h₂
  have t := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hx0) hg
  rw [mul_one,mul_left_comm,← mul_assoc] at t
  exact TreeR.not_lt_of_le t h₂

/-- Lower tracking bound: the released weight never exceeds what has arrived. -/
theorem yield_within {K P x : F} (hk : 𝟘 ≤ K) (hp : 𝟘 ≤ P) (hx : 𝟘 ≤ P + x) :
    yield (K*x) * P ≤ P + x := by
  apply TreeR.le_of_not_lt
  intro h
  have h₁ : yield (K*x) * P ≤ P := by
    have t := TreeR.mul_le_mul_of_nonneg_left hp (yield_le_one (K*x))
    rwa [mul_one,mul_comm] at t
  have h₂ : P + x < P := TreeR.lt_of_lt_of_le h h₁
  have hx0 : x < 𝟘 := by
    have t := TreeR.add_lt_add_right (-P) h₂
    rwa [add_comm P x,add_assoc,add_neg_cancel,add_zero] at t
  have hz : K*x ≤ 𝟘 := by
    have t := TreeR.mul_le_mul_of_nonneg_left hk (TreeR.le_of_lt hx0)
    rwa [mul_zero] at t
  rw [yield_zero hz,zero_mul] at h
  exact TreeR.not_lt_of_le hx h

end CNNA.PaperEWindow
