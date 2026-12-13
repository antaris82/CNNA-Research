import Phase3_0032.BitBisection

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

section
variable {K : Type} [TOField K]

abbrev p3afUnit (K : Type) [TOField K] := {s : TreeR K // 𝟘 ≤ s ∧ s ≤ 𝟙}

def p3afRatPoint (q : K) (h : 𝟘 ≤ q ∧ q ≤ 𝟙) : p3afUnit K :=
  ⟨ofQ q,TreeR.ofQ_le_ofQ h.1,TreeR.ofQ_le_ofQ h.2⟩

def p3afUnitZero : p3afUnit K := p3afRatPoint 𝟘 ⟨TOField.le_refl _,TOField.le_of_lt TOField.zero_lt_one⟩

def p3afUnitOne : p3afUnit K := p3afRatPoint 𝟙 ⟨TOField.le_of_lt TOField.zero_lt_one,TOField.le_refl _⟩

def p3afRationalBit (f : p3afUnit K → Bool) (q : K) : Bool :=
  if h : 𝟘 ≤ q ∧ q ≤ 𝟙 then f (p3afRatPoint q h) else false

theorem p3af_rational_bit_of_mem (f : p3afUnit K → Bool) (q : K) (h : 𝟘 ≤ q ∧ q ≤ 𝟙) :
    p3afRationalBit f q = f (p3afRatPoint q h) := by
  unfold p3afRationalBit
  rw [dite_eq_left h]

theorem p3af_unit_bit_endpoints (f : p3afUnit K → Bool)
    (h : ∀ z : p3afUnit K, ∃ k : TreeN, ∀ y : p3afUnit K, RClose z.val y.val (eps k) → f z = f y) :
    f p3afUnitZero = f p3afUnitOne := by
  have hr : ∀ z : TreeR K, 𝟘 ≤ z → z ≤ 𝟙 → ∃ k : TreeN, ∃ c : Bool,
      ∀ q : K, 𝟘 ≤ q → q ≤ 𝟙 → RClose z (ofQ q) (eps k) → p3afRationalBit f q = c := by
    intro z hz h'z
    let Z : p3afUnit K := ⟨z,hz,h'z⟩
    obtain ⟨k,hk⟩ := h Z
    refine ⟨k,f Z,?_⟩
    intro q hq h'q hc
    rw [p3af_rational_bit_of_mem f q ⟨hq,h'q⟩]
    exact (hk (p3afRatPoint q ⟨hq,h'q⟩) hc).symm
  have he := p3af_rational_bits_rigid (p3afRationalBit f) hr
  rw [p3af_rational_bit_of_mem f 𝟘 ⟨TOField.le_refl _,TOField.le_of_lt TOField.zero_lt_one⟩,
    p3af_rational_bit_of_mem f 𝟙 ⟨TOField.le_of_lt TOField.zero_lt_one,TOField.le_refl _⟩] at he
  exact he

def p3afUnitScale (a t : p3afUnit K) : p3afUnit K := by
  refine ⟨a.val*t.val,?_,?_⟩
  · exact (TreeR.nonneg_iff _).2 (TreeR.rnonneg_mul ((TreeR.nonneg_iff _).1 a.property.1) ((TreeR.nonneg_iff _).1 t.property.1))
  · have h := TreeR.mul_le_mul_of_nonneg_left a.property.1 t.property.2
    rw [mul_one] at h
    exact TreeR.le_trans h a.property.2

theorem p3af_unit_scale_zero (a : p3afUnit K) : p3afUnitScale a p3afUnitZero = p3afUnitZero := by
  apply Subtype.ext
  change a.val * 𝟘 = 𝟘
  rw [mul_zero]

theorem p3af_unit_scale_one (a : p3afUnit K) : p3afUnitScale a p3afUnitOne = a := by
  apply Subtype.ext
  change a.val * 𝟙 = a.val
  rw [mul_one]

theorem p3af_unit_scale_close (a s t : p3afUnit K) (k : TreeN) (h : RClose s.val t.val (eps k)) :
    RClose (p3afUnitScale a s).val (p3afUnitScale a t).val (eps k) := by
  have he : a.val * ofQ (eps k) ≤ ofQ (eps k) := by
    have hb := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (eps_nonneg k)) a.property.2
    rw [mul_comm (ofQ (eps k)) a.val,mul_one] at hb
    exact hb
  constructor
  · change a.val*s.val ≤ a.val*t.val + ofQ (eps k)
    have hb := TreeR.mul_le_mul_of_nonneg_left a.property.1 h.1
    rw [left_distrib] at hb
    exact TreeR.le_trans hb (TreeR.add_le_add_left _ he)
  · change a.val*t.val ≤ a.val*s.val + ofQ (eps k)
    have hb := TreeR.mul_le_mul_of_nonneg_left a.property.1 h.2
    rw [left_distrib] at hb
    exact TreeR.le_trans hb (TreeR.add_le_add_left _ he)

theorem p3af_unit_bit_constant (f : p3afUnit K → Bool)
    (h : ∀ z : p3afUnit K, ∃ k : TreeN, ∀ y : p3afUnit K, RClose z.val y.val (eps k) → f z = f y)
    (a : p3afUnit K) : f a = f p3afUnitZero := by
  have hg : ∀ z : p3afUnit K, ∃ k : TreeN, ∀ y : p3afUnit K, RClose z.val y.val (eps k) →
      f (p3afUnitScale a z) = f (p3afUnitScale a y) := by
    intro z
    obtain ⟨k,hk⟩ := h (p3afUnitScale a z)
    exact ⟨k,fun y hy => hk _ (p3af_unit_scale_close a z y k hy)⟩
  have he := p3af_unit_bit_endpoints (fun z => f (p3afUnitScale a z)) hg
  change f (p3afUnitScale a p3afUnitZero) = f (p3afUnitScale a p3afUnitOne) at he
  rw [p3af_unit_scale_zero,p3af_unit_scale_one] at he
  exact he.symm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3afUnit
#print axioms LocalStar.Rootless.p3afRatPoint
#print axioms LocalStar.Rootless.p3afUnitZero
#print axioms LocalStar.Rootless.p3afUnitOne
#print axioms LocalStar.Rootless.p3afRationalBit
#print axioms LocalStar.Rootless.p3af_rational_bit_of_mem
#print axioms LocalStar.Rootless.p3af_unit_bit_endpoints
#print axioms LocalStar.Rootless.p3afUnitScale
#print axioms LocalStar.Rootless.p3af_unit_scale_zero
#print axioms LocalStar.Rootless.p3af_unit_scale_one
#print axioms LocalStar.Rootless.p3af_unit_scale_close
#print axioms LocalStar.Rootless.p3af_unit_bit_constant
