import LocalStar.PolyIdentity
import TreeAnalysis.RationalOrder

open CSR CRing TField TOField
namespace LocalStar.Rootless.FiniteVacuumBand
open PolyId

abbrev Atom := QStar × QStar

def legal (xs : List Atom) : Prop :=
  ∀ x ∈ xs, (𝟘 : QStar) ≤ x.1 ∧ (𝟘 : QStar) ≤ x.2

def denominator (a b e : QStar) : QStar := a*b + e*e

def kernel (a b e : QStar) : QStar := e * inv (denominator a b e)

def inBand (a b : QStar) (x : Atom) : QStar :=
  if a ≤ x.1 ∧ x.1 ≤ b then x.2 else 𝟘

def bandMass (a b : QStar) : List Atom → QStar
  | [] => 𝟘
  | x :: xs => inBand a b x + bandMass a b xs

def rationalProbe (a b : QStar) : List Atom → QStar
  | [] => 𝟘
  | x :: xs => x.2 * kernel a b x.1 + rationalProbe a b xs

private theorem factor (a b e : QStar) :
    (a+b)*e + -(denominator a b e) = (e + -a)*(b + -e) := by
  let A := PE.var TreeN.zero
  let B := PE.var TreeN.one
  let E := PE.var (TreeN.succ TreeN.one)
  exact polyCheck_sound (ρ := lookup [a,b,e])
    (e₁ := (A+B)*E + PE.neg (A*B+E*E))
    (e₂ := (E+PE.neg A)*(B+PE.neg E)) (by decide +kernel)

private theorem denom_pos {a b e : QStar} (ha : 𝟘 < a) (hb : 𝟘 < b) (he : 𝟘 ≤ e) :
    𝟘 < denominator a b e :=
  TOField.lt_of_lt_of_le (TOField.mul_pos ha hb)
    (TOField.le_add_of_nonneg_right (TOField.mul_nonneg he he))

private theorem sum_pos {a b : QStar} (ha : 𝟘 < a) (hb : 𝟘 < b) : 𝟘 < a+b :=
  TOField.lt_of_lt_of_le ha (TOField.le_add_of_nonneg_right (TOField.le_of_lt hb))

theorem kernel_nonneg {a b e : QStar} (ha : 𝟘 < a) (hb : 𝟘 < b) (he : 𝟘 ≤ e) :
    𝟘 ≤ kernel a b e :=
  TOField.mul_nonneg he (TOField.le_of_lt (TOField.inv_pos (denom_pos ha hb he)))

theorem kernel_pos {a b e : QStar} (ha : 𝟘 < a) (hb : 𝟘 < b) (he : 𝟘 < e) :
    𝟘 < kernel a b e :=
  TOField.mul_pos he (TOField.inv_pos (denom_pos ha hb (TOField.le_of_lt he)))

theorem kernel_band_lower {a b e : QStar}
    (ha : 𝟘 < a) (hb : 𝟘 < b) (hal : a ≤ e) (hbr : e ≤ b) :
    inv (a+b) ≤ kernel a b e := by
  have he := TOField.le_trans (TOField.le_of_lt ha) hal
  have hd := denom_pos ha hb he
  have hs := sum_pos ha hb
  have hD : denominator a b e ≤ (a+b)*e := by
    change TOField.Nonneg ((a+b)*e + -(denominator a b e))
    rw [factor]
    exact TOField.nonneg_mul _ _ hal hbr
  have hleft := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.inv_pos hs)) hD
  have hboth := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos hd)) hleft
  rw [mul_assoc (inv (a+b)), mul_inv_cancel' (TOField.ne_of_lt hd).symm, mul_one,
    ← mul_assoc (inv (a+b)), inv_mul_cancel' (TOField.ne_of_lt hs).symm, one_mul] at hboth
  exact hboth

theorem kernel_tail_upper {a b e : QStar}
    (ha : 𝟘 < a) (hb : 𝟘 < b) (he : 𝟘 < e) :
    kernel a b e ≤ inv e := by
  have hp := TOField.le_of_lt he
  have hd : e*e ≤ denominator a b e := by
    unfold denominator
    rw [add_comm]
    exact TOField.le_add_of_nonneg_right (TOField.mul_nonneg (TOField.le_of_lt ha) (TOField.le_of_lt hb))
  have hi := TOField.inv_le_inv (TOField.mul_pos he he) hd
  have h := TOField.mul_le_mul_of_nonneg_left hp hi
  rw [inv_mul_distrib (TOField.ne_of_lt he).symm (TOField.ne_of_lt he).symm,
    ← mul_assoc, mul_inv_cancel' (TOField.ne_of_lt he).symm, one_mul] at h
  exact h

theorem kernel_low_upper {a b e : QStar}
    (ha : 𝟘 < a) (hb : 𝟘 < b) (he : 𝟘 ≤ e) :
    kernel a b e ≤ e * inv (a*b) := by
  have hd : a*b ≤ denominator a b e := TOField.le_add_of_nonneg_right (TOField.mul_nonneg he he)
  exact TOField.mul_le_mul_of_nonneg_left he (TOField.inv_le_inv (TOField.mul_pos ha hb) hd)

private theorem inBand_le (a b : QStar) (x : Atom) (ha : 𝟘 < a) (hb : 𝟘 < b)
    (hx : 𝟘 ≤ x.1 ∧ 𝟘 ≤ x.2) : inBand a b x * inv (a+b) ≤ x.2 * kernel a b x.1 := by
  by_cases h : a ≤ x.1 ∧ x.1 ≤ b
  · rw [inBand, ite_eq_left h]
    exact TOField.mul_le_mul_of_nonneg_left hx.2 (kernel_band_lower ha hb h.1 h.2)
  · rw [inBand, ite_eq_right h, zero_mul]
    exact TOField.mul_nonneg hx.2 (kernel_nonneg ha hb hx.1)

theorem finite_band (a b : QStar) (ha : 𝟘 < a) (hb : 𝟘 < b) (xs : List Atom) (hx : legal xs) :
    bandMass a b xs * inv (a+b) ≤ rationalProbe a b xs := by
  induction xs with
  | nil => rw [bandMass, rationalProbe, zero_mul]; exact TOField.le_refl 𝟘
  | cons x xs ih =>
      rw [bandMass, rationalProbe, right_distrib]
      exact TOField.add_le_add (inBand_le a b x ha hb (hx x (List.mem_cons_self ..)))
        (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)))

theorem finite_band_error (a b ε : QStar) (ha : 𝟘 < a) (hb : 𝟘 < b)
    (xs : List Atom) (hx : legal xs) (herr : rationalProbe a b xs ≤ ε) :
    bandMass a b xs ≤ (a+b)*ε := by
  have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (sum_pos ha hb))
    (TOField.le_trans (finite_band a b ha hb xs hx) herr)
  rw [mul_comm (bandMass a b xs), ← mul_assoc, mul_inv_cancel' (TOField.ne_of_lt (sum_pos ha hb)).symm,
    one_mul] at h
  exact h

theorem bandMass_nonneg (a b : QStar) (xs : List Atom) (hx : legal xs) :
    𝟘 ≤ bandMass a b xs := by
  induction xs with
  | nil => exact TOField.le_refl 𝟘
  | cons x xs ih =>
      have hentry : 𝟘 ≤ inBand a b x := by
        unfold inBand
        by_cases h : a ≤ x.1 ∧ x.1 ≤ b
        · rw [ite_eq_left h]
          exact (hx x (List.mem_cons_self ..)).2
        · rw [ite_eq_right h]
          exact TOField.le_refl 𝟘
      rw [bandMass]
      exact TOField.zero_le_of_nonneg (TOField.nonneg_add _ _ (TOField.nonneg_of_zero_le hentry)
        (TOField.nonneg_of_zero_le (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)))))

theorem zero_probe_empty_band (a b : QStar) (ha : 𝟘 < a) (hb : 𝟘 < b)
    (xs : List Atom) (hx : legal xs) (hz : rationalProbe a b xs = 𝟘) :
    bandMass a b xs = 𝟘 := by
  have ht := finite_band_error a b 𝟘 ha hb xs hx (TOField.le_of_eq hz)
  rw [mul_zero] at ht
  exact TOField.le_antisymm ht (bandMass_nonneg a b xs hx)

theorem endpoint_kernel (a b : QStar) (ha : 𝟘 < a) (hb : 𝟘 < b) :
    kernel a b a = inv (a+b) := by
  have h := factor a b a
  rw [add_neg_cancel, zero_mul] at h
  have he : denominator a b a = (a+b)*a :=
    (eq_of_add_neg_eq_zero h).symm
  unfold kernel
  rw [he, inv_mul_distrib (TOField.ne_of_lt (sum_pos ha hb)).symm (TOField.ne_of_lt ha).symm,
    mul_comm (inv (a+b)), ← mul_assoc, mul_inv_cancel' (TOField.ne_of_lt ha).symm, one_mul]

theorem endpoint_exact (a b w : QStar) (ha : 𝟘 < a) (hb : 𝟘 < b) (hab : a ≤ b) :
    bandMass a b [(a,w)] * inv (a+b) = rationalProbe a b [(a,w)] := by
  rw [bandMass, bandMass, rationalProbe, rationalProbe, add_zero, add_zero, inBand,
    ite_eq_left (show a ≤ a ∧ a ≤ b from ⟨TOField.le_refl a,hab⟩), endpoint_kernel a b ha hb]

end LocalStar.Rootless.FiniteVacuumBand

#print axioms LocalStar.Rootless.FiniteVacuumBand.kernel_nonneg
#print axioms LocalStar.Rootless.FiniteVacuumBand.kernel_pos
#print axioms LocalStar.Rootless.FiniteVacuumBand.kernel_band_lower
#print axioms LocalStar.Rootless.FiniteVacuumBand.kernel_tail_upper
#print axioms LocalStar.Rootless.FiniteVacuumBand.kernel_low_upper
#print axioms LocalStar.Rootless.FiniteVacuumBand.finite_band
#print axioms LocalStar.Rootless.FiniteVacuumBand.finite_band_error
#print axioms LocalStar.Rootless.FiniteVacuumBand.bandMass_nonneg
#print axioms LocalStar.Rootless.FiniteVacuumBand.zero_probe_empty_band
#print axioms LocalStar.Rootless.FiniteVacuumBand.endpoint_exact
