module

public import LocalStar.CliffordShell
public import LocalStar.FiveNonSquare

@[expose] public section

/-!
# Task 34, Phase E3 / G — `QStar[ω]` is a field

In the concrete Clifford model of the nonroot five-neighbour shell (`LocalStar.CliffordShell`), the
elements `z a b = a + b ω` (`ω` the pseudoscalar, `ω² = 5`) multiply by
`(a + b ω)(c + d ω) = (a c + 5 b d) + (a d + b c) ω` (`zomega_mul`) and commute (`zomega_comm`).

With `five_not_square` (Phase G: no element of `QStar` squares to `5`), the norm
`N(a, b) = a² − 5 b²` vanishes only at `a = b = 0` (`norm5_eq_zero`), so
* `z 1 0` is a two-sided unit of this subalgebra (`zomega_one_mul`),
* every `a + b ω` with `(a, b) ≠ (0, 0)` has the explicit inverse
  `(a / N) + (−b / N) ω` (`zomega_inv`),
* and the product has no zero divisors (`zomega_no_zero_divisors`).

The map `(a, b) ↦ a + b ω` is injective (`zom_eq`: scalar coordinate `a`, pseudoscalar coordinate
`−8 b`; `zom_injective`), so `zom a b ≠ 0` exactly when `(a, b) ≠ (0, 0)`, `1 ≠ 0`
(`zom_one_ne_zero`), and every nonzero element is invertible (`zomega_inv_of_ne`).

Hence the subalgebra spanned by `1` and `ω` is a **quadratic field** over `QStar` (a constructive
copy of `QStar(√5)`, with `ω` playing the role of `√5`).  This is an algebraic field inside the
concrete Clifford model; it is **not** an element of `TreeR QStar`, and no ordered real root of `5`
or approximation algorithm is constructed here (the two roots `±ω` are distinct, `test_two_roots`,
but not ordered).

**Icosahedral gate (not formalized).**  The presence of this field, of the Hamilton-type product of
`LocalStar.TransverseQuaternion`, and of the order-ten lift `u` of the chosen shell Coxeter element
does **not** produce twelve icosahedron vertices, their adjacency relation, neighbour coplanarities
or a nondegeneracy condition; no icosahedral classification is internalised here.

Controls (`Task34GTests`): `4` is a square, `5` is not; `ω² = 5`; `ω⁻¹ = ω / 5`; `ω ≠ −ω`.
-/

open CSR CRing TField TOField

namespace LocalStar
namespace Cliff

open Zorn PolyId FiveSq

/-- `a + b ω` in the shell Clifford model. -/
def zom (a b : QStar) : C4 QStar := LS.add (LS.scal a) (LS.mul (LS.scal b) omegaS)

/-- The norm `a² − 5 b²`. -/
def norm5 (a b : QStar) : QStar := a * a + -(fiveQ * (b * b))

theorem zom_mul (a b c d : QStar) :
    LS.mul (zom a b) (zom c d) = zom (a * c + fiveQ * (b * d)) (a * d + b * c) :=
  zomega_mul a b c d

/-- **Unit**: `z 1 0` is a two-sided identity on `QStar[ω]`. -/
theorem zomega_one_mul (c d : QStar) : LS.mul (zom 𝟙 𝟘) (zom c d) = zom c d := by
  rw [zom_mul, one_mul, one_mul]
  repeat rw [zero_mul]
  repeat rw [mul_zero]
  repeat rw [add_zero]

theorem zomega_mul_one (c d : QStar) : LS.mul (zom c d) (zom 𝟙 𝟘) = zom c d := by
  rw [zom_mul, mul_one, mul_one]
  repeat rw [mul_zero]
  repeat rw [add_zero]
  rw [zero_add]

/-- **Anisotropy of the norm** (from Phase G). -/
theorem norm5_ne_zero {a b : QStar} (h : ¬ (a = 𝟘 ∧ b = 𝟘)) : norm5 a b ≠ 𝟘 :=
  fun e => h (norm5_eq_zero e)

theorem c_inv1 : polyCheck (vv i0 * (vv i0 * vv i2) + fiveS PE.one * (vv i1 * (-vv i1 * vv i2)))
    ((vv i0 * vv i0 + -(fiveS PE.one * (vv i1 * vv i1))) * vv i2) = true := by decide +kernel
theorem c_inv2 : polyCheck (vv i0 * (-vv i1 * vv i2) + vv i1 * (vv i0 * vv i2)) PE.zero = true := by decide +kernel

theorem id_inv1 (a b i : QStar) : a * (a * i) + fiveQ * (b * (-b * i)) = norm5 a b * i :=
  polyCheck_sound (lookup [a, b, i]) c_inv1
theorem id_inv2 (a b i : QStar) : a * (-b * i) + b * (a * i) = 𝟘 :=
  polyCheck_sound (lookup [a, b, i]) c_inv2

/-- **Field: explicit inverses.** Every `a + b ω` with `(a, b) ≠ (0, 0)` is invertible, with inverse
`(a / N) + (−b / N) ω`, `N = a² − 5 b²`. -/
theorem zomega_inv {a b : QStar} (h : ¬ (a = 𝟘 ∧ b = 𝟘)) :
    LS.mul (zom a b) (zom (a * inv (norm5 a b)) (-b * inv (norm5 a b))) = zom 𝟙 𝟘 := by
  rw [zom_mul, id_inv1, id_inv2, mul_inv_cancel' (norm5_ne_zero h)]

theorem zomega_inv' {a b : QStar} (h : ¬ (a = 𝟘 ∧ b = 𝟘)) :
    LS.mul (zom (a * inv (norm5 a b)) (-b * inv (norm5 a b))) (zom a b) = zom 𝟙 𝟘 := by
  unfold zom
  rw [zomega_comm]
  exact zomega_inv h

theorem zom_assoc (x y w : C4 QStar) : LS.mul (LS.mul x y) w = LS.mul x (LS.mul y w) := cmul_assoc _ _ _ _ x y w

/-- **No zero divisors**: if `(a + b ω)(c + d ω) = 0` and `(a, b) ≠ (0, 0)` then `c + d ω = 0`. -/
theorem zomega_no_zero_divisors {a b c d : QStar} (h : ¬ (a = 𝟘 ∧ b = 𝟘))
    (hz : LS.mul (zom a b) (zom c d) = zom 𝟘 𝟘) : zom c d = zom 𝟘 𝟘 := by
  have e := congrArg (LS.mul (zom (a * inv (norm5 a b)) (-b * inv (norm5 a b)))) hz
  rw [← zom_assoc, zomega_inv' h, zomega_one_mul, zom_mul] at e
  rw [e]
  repeat rw [mul_zero]
  repeat rw [add_zero]

/-! ## Coordinates and injectivity of `(a, b) ↦ a + b ω` -/

/-- The element with scalar coordinate `a`, top coordinate `t` and all other coordinates `z`. -/
def zexp {S : Type} (z a t : S) : C4 S :=
  ⟨⟨⟨⟨a, z⟩, ⟨z, z⟩⟩, ⟨⟨z, z⟩, ⟨z, z⟩⟩⟩, ⟨⟨⟨z, z⟩, ⟨z, z⟩⟩, ⟨⟨z, z⟩, ⟨z, t⟩⟩⟩⟩

theorem c_zexp : checkC (LPv.add (LPv.scal (vv i0)) (LPv.mul (LPv.scal (vv i1)) (topG PE.zero (vv i12))))
    (zexp PE.zero (vv i0) (vv i1 * vv i12)) = true := by decide +kernel

/-- **Coordinates**: `a + b ω` has scalar coordinate `a`, pseudoscalar coordinate `−8 b` and no
other component. -/
theorem zom_eq (a b : QStar) : zom a b = zexp 𝟘 a (b * -eight) := by
  have h := eqC_of_check (valV a b 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2)
    (-eight)) c_zexp
  rw [evZ] at h
  exact h

/-- `5 ≠ 0` in `QStar` (since `0 · 0 = 0` is not `5`). -/
theorem fiveQ_ne_zero : fiveQ ≠ 𝟘 := fun e => five_not_square 𝟘 ((zero_mul _).trans e.symm)

theorem neg_eight_ne_zero : -eight ≠ 𝟘 := by
  intro e
  have h := omega_scalar
  rw [e, zero_mul, zero_mul] at h
  exact fiveQ_ne_zero h.symm

/-- **Injectivity**: `a + b ω = c + d ω` only if `a = c` and `b = d`. -/
theorem zom_injective {a b c d : QStar} (h : zom a b = zom c d) : a = c ∧ b = d := by
  rw [zom_eq, zom_eq] at h
  unfold zexp at h
  injection h with h1 h2
  injection h1 with h1
  injection h1 with h1
  injection h1 with h1
  injection h2 with _ h2
  injection h2 with _ h2
  injection h2 with _ h2
  refine ⟨h1, ?_⟩
  rw [mul_comm b, mul_comm d] at h2
  exact mul_left_cancel' neg_eight_ne_zero h2

/-- **Field (summary)**: a nonzero element `a + b ω ≠ 0` has an inverse in `QStar[ω]`. -/
theorem zomega_inv_of_ne {a b : QStar} (h : zom a b ≠ zom 𝟘 𝟘) :
    ∃ c d : QStar, LS.mul (zom a b) (zom c d) = zom 𝟙 𝟘 := by
  refine ⟨a * inv (norm5 a b), -b * inv (norm5 a b), zomega_inv ?_⟩
  intro ⟨ha, hb⟩
  rw [ha, hb] at h
  exact h rfl

/-- The unit and zero of `QStar[ω]` are distinct. -/
theorem zom_one_ne_zero : zom 𝟙 𝟘 ≠ zom 𝟘 𝟘 := fun h => zero_ne_one (zom_injective h).1.symm


namespace Task34GTests

/-- Control: `4` **is** a square in `QStar` (the non-square argument is specific to `5`). -/
theorem test_four_square : (𝟙 + 𝟙 : QStar) * (𝟙 + 𝟙) = fourS 𝟙 :=
  polyCheck_sound (lookup [(𝟙 : QStar)]) (e₁ := (PE.one + PE.one) * (PE.one + PE.one))
    (e₂ := fourS PE.one) (by decide +kernel)

/-- Control: `1 = 1²` is a square, `5` is not. -/
theorem test_five_vs_one : (𝟙 : QStar) * 𝟙 = 𝟙 ∧ ∀ x : QStar, x * x ≠ fiveQ :=
  ⟨one_mul _, five_not_square⟩

/-- `ω · ω = 5` inside `QStar[ω]`. -/
theorem test_omega_sq : LS.mul (zom 𝟘 𝟙) (zom 𝟘 𝟙) = zom fiveQ 𝟘 := by
  rw [zom_mul]
  repeat rw [zero_mul]
  repeat rw [mul_zero]
  repeat rw [mul_one]
  repeat rw [zero_add]
  repeat rw [add_zero]

/-- The explicit inverse of `ω` is `ω / 5`. -/
theorem test_omega_inv : LS.mul (zom 𝟘 𝟙) (zom 𝟘 (inv fiveQ)) = zom 𝟙 𝟘 := by
  rw [zom_mul]
  repeat rw [zero_mul]
  repeat rw [mul_zero]
  rw [one_mul, mul_inv_cancel' fiveQ_ne_zero]
  repeat rw [zero_add]
  repeat rw [add_zero]

/-- The two roots `±ω` of `X² = 5` are distinct elements of `QStar[ω]`. -/
theorem test_two_roots : zom 𝟘 𝟙 ≠ zom 𝟘 (-𝟙) := fun h => by
  have e := (zom_injective h).2
  have e2 : (𝟙 : QStar) + 𝟙 = 𝟘 := (congrArg (· + 𝟙) e).trans (neg_add_cancel _)
  apply five_not_square 𝟙
  show 𝟙 * 𝟙 = 𝟙 + 𝟙 + 𝟙 + 𝟙 + 𝟙
  rw [e2, zero_add, e2, zero_add, one_mul]

end Task34GTests

end Cliff
end LocalStar

end
