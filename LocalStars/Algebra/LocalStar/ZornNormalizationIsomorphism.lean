module

public import LocalStar.ZornProperties

@[expose] public section

/-!
# B35.1 – Die normkomponierenden Zorn-Normierungen bilden eine Isomorphieklasse

`zmulSZ λ μ` skaliert die beiden Kreuzprodukte. Bekannt (`zmulSZ_composition_iff`): Normkomposition
genau bei `λ μ = 1`. Hier: Die Diagonalumskalierung `x₁ ↦ t x₁`, `α₁ ↦ s α₁` mit `t s = 1`
transportiert `(λ, μ)` nach `(λ s, μ t)`. Daraus folgt:

* `zmulSZ λ μ` ist genau dann durch eine normerhaltende multiplikative Abbildung in das Standardprodukt
  abbildbar, wenn `λ μ = 1` (`zmulSZ_normIso_standard_iff`).
* Für `λ μ = 1` ist `diagZ λ μ` ein unitaler, normerhaltender, additiver, bijektiver Produktisomorphismus
  auf das Standardprodukt (`zmulSZ_iso_standard`).

Die Transportidentität gilt nur modulo `t s = 1`; sie wird als Polynomidentität
`LHS = RHS + (t s − 1)·R` mit explizitem Rest `R` vom Kernel geprüft (`c_diag`).
-/

open CSR CRing

namespace LocalStar
namespace Zorn
open PolyId

section Generic
variable {α : Type} [Add α] [Mul α] [Neg α]
/-- Diagonale Umskalierung der ersten Vektor- und Kovektorkoordinate. -/
def diagG (t s : α) (z : Z8 α) : Z8 α := ⟨z.a, t * z.x1, z.x2, z.x3, s * z.l1, z.l2, z.l3, z.d⟩
end Generic

def pT : PE := PE.var k16
def pS : PE := PE.var (vs k16)
def pL : PE := PE.var (vs (vs k16))
def pM : PE := PE.var (vs (vs (vs k16)))

def rDiag : Z8 PE :=
  ⟨-((sZ.x1) * (sW.l1)),
   PE.zero,
   -((sZ.l1) * (sW.l3) * pM) + ((sZ.l3) * (sW.l1) * pM),
   ((sZ.l1) * (sW.l2) * pM) + -((sZ.l2) * (sW.l1) * pM),
   PE.zero,
   ((sZ.x1) * (sW.x3) * pL) + -((sZ.x3) * (sW.x1) * pL),
   -((sZ.x1) * (sW.x2) * pL) + ((sZ.x2) * (sW.x1) * pL),
   -((sZ.l1) * (sW.x1))⟩

def rNorm : PE := -((sZ.x1) * (sZ.l1))

theorem c_diag : checkZ (diagG pT pS (zmulS pL pM sZ sW))
    (addG (zmulS (pL * pS) (pM * pT) (diagG pT pS sZ) (diagG pT pS sW))
      (smulG (pT * pS + -PE.one) rDiag)) = true := by decide +kernel

theorem c_diagNorm : polyCheck (normG (diagG pT pS sZ)) (normG sZ + (pT * pS + -PE.one) * rNorm) = true := by
  decide +kernel

section Ring
variable {K : Type} [CRing K]

theorem addG_smulG_zero (u v : Z8 K) : addG u (smulG 𝟘 v) = u := by
  have hz : ∀ x y : K, x + 𝟘 * y = x := fun x y => by rw [zero_mul, add_zero]
  cases u
  exact z8_ext (hz _ _) (hz _ _) (hz _ _) (hz _ _) (hz _ _) (hz _ _) (hz _ _) (hz _ _)

/-- **Transport der Normierungsparameter**: `t s = 1` ⇒ `D(z ·_{λ,μ} w) = Dz ·_{λs, μt} Dw`. -/
theorem diagG_transport (t s lam mu : K) (h : t * s = 𝟙) (z w : Z8 K) :
    diagG t s (zmulS lam mu z w) = zmulS (lam * s) (mu * t) (diagG t s z) (diagG t s w) := by
  have e := eqZ_of_check (lookup (toL z ++ (toL w ++ [t, s, lam, mu]))) c_diag
  change diagG t s (zmulS lam mu z w) =
    addG (zmulS (lam * s) (mu * t) (diagG t s z) (diagG t s w))
      (smulG (t * s + -𝟙) (evZ (lookup (toL z ++ (toL w ++ [t, s, lam, mu]))) rDiag)) at e
  rw [h, add_neg_cancel, addG_smulG_zero] at e
  exact e

theorem diagG_norm (t s : K) (h : t * s = 𝟙) (z : Z8 K) : normG (diagG t s z) = normG z := by
  have e := polyCheck_sound (lookup (toL z ++ (toL z ++ [t, s]))) c_diagNorm
  change normG (diagG t s z) = normG z + (t * s + -𝟙) * rNorm.eval (lookup (toL z ++ (toL z ++ [t, s]))) at e
  rw [h, add_neg_cancel, zero_mul, add_zero] at e
  exact e
end Ring

/-- Die Umskalierung auf `Z₄`. -/
def diagZ (t s : QStar) (z : Z4) : Z4 := ofZ8 (diagG t s (toZ8 z))

theorem toZ8_diagZ (t s : QStar) (z : Z4) : toZ8 (diagZ t s z) = diagG t s (toZ8 z) := toZ8_ofZ8 _

theorem diagZ_transport (t s lam mu : QStar) (h : t * s = 𝟙) (z w : Z4) :
    diagZ t s (zmulSZ lam mu z w) = zmulSZ (lam * s) (mu * t) (diagZ t s z) (diagZ t s w) :=
  Z4_ext (by
    rw [toZ8_diagZ, toZ8_zmulSZ, toZ8_zmulSZ, toZ8_diagZ, toZ8_diagZ]
    exact diagG_transport t s lam mu h _ _)

theorem diagZ_norm (t s : QStar) (h : t * s = 𝟙) (z : Z4) : normZ (diagZ t s z) = normZ z := by
  rw [normZ_coord, normZ_coord, toZ8_diagZ]
  exact diagG_norm t s h _

theorem diagZ_one (t s : QStar) : diagZ t s oneZ = oneZ :=
  Z4_ext (by
    rw [toZ8_diagZ, toZ8_one]
    exact z8_ext rfl (mul_zero t) rfl rfl (mul_zero s) rfl rfl rfl)

theorem diagZ_add (t s : QStar) (z w : Z4) : diagZ t s (addZ z w) = addZ (diagZ t s z) (diagZ t s w) :=
  Z4_ext (by
    rw [toZ8_diagZ, toZ8_add, toZ8_add, toZ8_diagZ, toZ8_diagZ]
    exact z8_ext rfl (left_distrib _ _ _) rfl rfl (left_distrib _ _ _) rfl rfl rfl)

theorem diagZ_inverse (t s : QStar) (h : t * s = 𝟙) (z : Z4) : diagZ s t (diagZ t s z) = z :=
  Z4_ext (by
    rw [toZ8_diagZ, toZ8_diagZ]
    have h' : s * t = 𝟙 := by rw [mul_comm]; exact h
    exact z8_ext rfl (by show s * (t * _) = _; rw [← mul_assoc, h', one_mul]) rfl rfl
      (by show t * (s * _) = _; rw [← mul_assoc, h, one_mul]) rfl rfl rfl)

/-- **B35.1**: Für `λ μ = 1` ist `diagZ λ μ` ein unitaler, normerhaltender, additiver, bijektiver
Isomorphismus von `zmulSZ λ μ` auf das Standardprodukt `zmul`. -/
theorem zmulSZ_iso_standard (lam mu : QStar) (h : lam * mu = 𝟙) :
    (∀ z w, diagZ lam mu (zmulSZ lam mu z w) = zmul (diagZ lam mu z) (diagZ lam mu w)) ∧
    diagZ lam mu oneZ = oneZ ∧
    (∀ z, normZ (diagZ lam mu z) = normZ z) ∧
    (∀ z w, diagZ lam mu (addZ z w) = addZ (diagZ lam mu z) (diagZ lam mu w)) ∧
    (∀ z, diagZ mu lam (diagZ lam mu z) = z) ∧ (∀ z, diagZ lam mu (diagZ mu lam z) = z) := by
  have h' : mu * lam = 𝟙 := by rw [mul_comm]; exact h
  refine ⟨fun z w => ?_, diagZ_one lam mu, diagZ_norm lam mu h, diagZ_add lam mu,
    diagZ_inverse lam mu h, diagZ_inverse mu lam h'⟩
  rw [diagZ_transport lam mu lam mu h, h, h', zmulSZ_one]

/-- **B35.1 (Charakterisierung)**: `zmulSZ λ μ` besitzt eine normerhaltende multiplikative Abbildung in
das Standardprodukt genau dann, wenn `λ μ = 1`. Die Hinrichtung braucht weder Einserhaltung,
Additivität noch Bijektivität. -/
theorem zmulSZ_normIso_standard_iff (lam mu : QStar) :
    (∃ φ : Z4 → Z4, (∀ z w, φ (zmulSZ lam mu z w) = zmul (φ z) (φ w)) ∧ ∀ z, normZ (φ z) = normZ z) ↔
      lam * mu = 𝟙 := by
  constructor
  · rintro ⟨φ, hm, hn⟩
    apply (zmulSZ_composition_iff lam mu).mp
    intro z w
    rw [← hn (zmulSZ lam mu z w), hm, normZ_mul, hn, hn]
  · intro h
    exact ⟨diagZ lam mu, (zmulSZ_iso_standard lam mu h).1, (zmulSZ_iso_standard lam mu h).2.2.1⟩

/-- **B35.1 (eine Isomorphieklasse)**: Zwei normkomponierende Normierungen `λ μ = 1`, `λ' μ' = 1` sind
durch `diagZ (λ μ') (μ λ')` isomorph. -/
theorem zmulSZ_iso_pair (lam mu lam' mu' : QStar) (h : lam * mu = 𝟙) (h' : lam' * mu' = 𝟙) (z w : Z4) :
    diagZ (lam * mu') (mu * lam') (zmulSZ lam mu z w) =
      zmulSZ lam' mu' (diagZ (lam * mu') (mu * lam') z) (diagZ (lam * mu') (mu * lam') w) := by
  have hts : lam * mu' * (mu * lam') = 𝟙 := by
    rw [mul_assoc, ← mul_assoc mu' mu lam', mul_comm mu' mu, mul_assoc mu mu' lam',
      mul_comm mu' lam', h', mul_one, h]
  have e1 : lam * (mu * lam') = lam' := by rw [← mul_assoc, h, one_mul]
  have e2 : mu * (lam * mu') = mu' := by rw [← mul_assoc, mul_comm mu lam, h, one_mul]
  rw [diagZ_transport _ _ lam mu hts, e1, e2]

theorem diagZ_smul (t s c : QStar) (z : Z4) :
    diagZ t s (smulZ c z) = smulZ c (diagZ t s z) :=
  Z4_ext (by
    rw [toZ8_diagZ, toZ8_smul, toZ8_smul, toZ8_diagZ]
    exact z8_ext rfl (CSR.mul_left_comm t c (toZ8 z).x1) rfl rfl
      (CSR.mul_left_comm s c (toZ8 z).l1) rfl rfl rfl)

end Zorn
end LocalStar

end
