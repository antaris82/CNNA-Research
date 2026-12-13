module

public import LocalStar.ZornCarrier

@[expose] public section

/-!
# Orientation, the two cross products and the oriented Zorn product on `Z₄` (Task 14, III–IV)

**Orientation** (`vol`).  The explicit three-dimensional determinant of the coordinates in the
Foundation transverse basis `fT`: trilinear (`vol_add1/2/3`, `vol_smul1/2/3`), alternating
(`vol_swap12`, `vol_swap23`, `vol_rep12`, `vol_rep23`, `vol_rep13`), normalised by
`vol(fT a, fT b, fT c) = 1` (`vol_basis`), hence nonzero.  Change of basis
(`vol_change_basis`): `vol(Σaᵢgᵢ, Σbᵢgᵢ, Σcᵢgᵢ) = det(a, b, c) vol(g₁, g₂, g₃)`.

**Dual (inverse) volume** `volD` on `T*`: the determinant of dual coordinates, normalised on the
dual basis (`volD_basis`), so `vol(fT) · volD(fT*) = 1` (`vol_volD_inverse`); the pairing
determinant `det[αᵢ(xⱼ)] = volD(α) vol(x)` (`pair_det`) shows that this normalisation is forced
by the duality, not chosen.

**Cross products** with different codomains:
* `crossTT : T × T → T*`, `crossTT x y (z) = vol(x, y, z)` (definition);
* `crossDD : T* × T* → T`, characterised by `γ(crossDD α β) = volD(α, β, γ)` for all `γ`
  (`crossDD_eval`, `crossDD_unique`).
Bilinear, antisymmetric, vanishing on repeated arguments, orthogonal to their arguments, and the
Binet–Cauchy identity `(x × y)(α × β) = α(x)β(y) − α(y)β(x)` (`cross_binet`).

**Product** (`zmul`): `(a, x, α, d)(c, y, β, e) =
(ac + β(x), a y + e x − crossDD α β, c α + d β + crossTT x y, d e + α(y))`.
Its coordinates are Zorn's vector-matrix product (`toZ8_zmul`).
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

/-! ## The volume form on `T` -/

/-- The explicit volume form `vol : T × T × T → QStar` (determinant in the basis `fT`). -/
def vol (x y z : TT) : QStar :=
  det3 (cx x t3a) (cx x t3b) (cx x t3c) (cx y t3a) (cx y t3b) (cx y t3c) (cx z t3a) (cx z t3b) (cx z t3c)

theorem vol_cyc (x y z : TT) : vol x y z = vol y z x := det3_cyc _ _ _ _ _ _ _ _ _

theorem vol_swap12 (x y z : TT) : vol x y z = -vol y x z := det3_swap12 _ _ _ _ _ _ _ _ _

theorem vol_add3 (x y z z' : TT) : vol x y (addT z z') = vol x y z + vol x y z' :=
  det3_add3 _ _ _ _ _ _ _ _ _ _ _ _

theorem vol_smul3 (c : QStar) (x y z : TT) : vol x y (smulT c z) = c * vol x y z :=
  det3_smul3 _ _ _ _ _ _ _ _ _ c

theorem vol_cyc2 (x y z : TT) : vol x y z = vol z x y := (vol_cyc x y z).trans (vol_cyc y z x)

theorem vol_add1 (x x' y z : TT) : vol (addT x x') y z = vol x y z + vol x' y z := by
  rw [vol_cyc, vol_add3, ← vol_cyc x y z, ← vol_cyc x' y z]

theorem vol_add2 (x y y' z : TT) : vol x (addT y y') z = vol x y z + vol x y' z := by
  rw [vol_cyc2, vol_add3, ← vol_cyc2 x y z, ← vol_cyc2 x y' z]

theorem vol_smul1 (c : QStar) (x y z : TT) : vol (smulT c x) y z = c * vol x y z := by
  rw [vol_cyc, vol_smul3, ← vol_cyc x y z]

theorem vol_smul2 (c : QStar) (x y z : TT) : vol x (smulT c y) z = c * vol x y z := by
  rw [vol_cyc2, vol_smul3, ← vol_cyc2 x y z]

theorem vol_swap23 (x y z : TT) : vol x y z = -vol x z y := by
  rw [vol_cyc, vol_swap12, ← vol_cyc x z y]

theorem vol_rep12 (x z : TT) : vol x x z = 𝟘 := det3_rep _ _ _ _ _ _

theorem vol_rep23 (x y : TT) : vol x y y = 𝟘 := by rw [vol_cyc, vol_rep12]

theorem vol_rep13 (x y : TT) : vol x y x = 𝟘 := by rw [vol_cyc2, vol_rep12]

theorem vol_zero1 (y z : TT) : vol zeroT y z = 𝟘 := by
  have e : vol (smulT 𝟘 zeroT) y z = 𝟘 * vol zeroT y z := vol_smul1 𝟘 zeroT y z
  rw [zero_mul] at e
  have hz0 : smulT 𝟘 zeroT = zeroT := TT_ext fun i => mul_zero _
  rw [hz0] at e
  exact e

/-- **Normalisation**: `vol(e₁ − e₀, e₂ − e₀, e₃ − e₀) = 1`. -/
theorem vol_basis : vol (fT t3a) (fT t3b) (fT t3c) = 𝟙 := by
  unfold vol
  rw [cx_fT_aa, cx_fT_ab, cx_fT_ac, cx_fT_ba, cx_fT_bb, cx_fT_bc, cx_fT_ca, cx_fT_cb, cx_fT_cc]
  exact det3_id

/-- The volume form is **nonzero**. -/
theorem vol_ne_zero : ∃ x y z : TT, vol x y z ≠ 𝟘 :=
  ⟨fT t3a, fT t3b, fT t3c, by rw [vol_basis]; exact one_ne_zero'⟩

/-- Coordinates of a linear combination of three vectors. -/
theorem cx_comb (a1 a2 a3 : QStar) (g1 g2 g3 : TT) (j : Child three) :
    cx (addT (addT (smulT a1 g1) (smulT a2 g2)) (smulT a3 g3)) j =
    lc3 a1 a2 a3 (cx g1 j) (cx g2 j) (cx g3 j) := rfl

/-- The linear combination `Σ aᵢ gᵢ`. -/
def comb (a1 a2 a3 : QStar) (g1 g2 g3 : TT) : TT := addT (addT (smulT a1 g1) (smulT a2 g2)) (smulT a3 g3)

/-- **Change of basis**: `vol(Σ aᵢ gᵢ, Σ bᵢ gᵢ, Σ cᵢ gᵢ) = det(a, b, c) · vol(g₁, g₂, g₃)`. -/
theorem vol_change_basis (a1 a2 a3 b1 b2 b3 c1 c2 c3 : QStar) (g1 g2 g3 : TT) :
    vol (comb a1 a2 a3 g1 g2 g3) (comb b1 b2 b3 g1 g2 g3) (comb c1 c2 c3 g1 g2 g3) =
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 * vol g1 g2 g3 :=
  det3_mul a1 a2 a3 b1 b2 b3 c1 c2 c3 _ _ _ _ _ _ _ _ _

/-- **Cramer's rule / frames**: for any three vectors,
`vol(g₁,g₂,g₃) x = vol(x,g₂,g₃) g₁ + vol(g₁,x,g₃) g₂ + vol(g₁,g₂,x) g₃`. -/
theorem vol_cramer (g1 g2 g3 x : TT) :
    smulT (vol g1 g2 g3) x = comb (vol x g2 g3) (vol g1 x g3) (vol g1 g2 x) g1 g2 g3 := by
  apply TT_ext_cx
  · exact cramer1 _ _ _ _ _ _ _ _ _ _ _ _
  · exact cramer2 _ _ _ _ _ _ _ _ _ _ _ _
  · exact cramer3 _ _ _ _ _ _ _ _ _ _ _ _

/-- A frame with nonzero volume is a **basis** of `T`: it spans (with Cramer coefficients) and
is linearly independent. -/
theorem frame_basis {g1 g2 g3 : TT} (h : vol g1 g2 g3 ≠ 𝟘) :
    (∀ x : TT, ∃ a1 a2 a3 : QStar, x = comb a1 a2 a3 g1 g2 g3) ∧
    (∀ a1 a2 a3 : QStar, comb a1 a2 a3 g1 g2 g3 = zeroT → a1 = 𝟘 ∧ a2 = 𝟘 ∧ a3 = 𝟘) := by
  refine ⟨fun x => ?_, fun a1 a2 a3 hz => ?_⟩
  · refine ⟨inv (vol g1 g2 g3) * vol x g2 g3, inv (vol g1 g2 g3) * vol g1 x g3,
      inv (vol g1 g2 g3) * vol g1 g2 x, ?_⟩
    have hl : smulT (inv (vol g1 g2 g3)) (smulT (vol g1 g2 g3) x) = x := TT_ext fun i => by
      show inv (vol g1 g2 g3) * (vol g1 g2 g3 * x.1 i) = x.1 i
      rw [← mul_assoc, inv_mul_cancel' h, one_mul]
    calc x = smulT (inv (vol g1 g2 g3)) (smulT (vol g1 g2 g3) x) := hl.symm
      _ = smulT (inv (vol g1 g2 g3)) (comb (vol x g2 g3) (vol g1 x g3) (vol g1 g2 x) g1 g2 g3) := by
          rw [vol_cramer g1 g2 g3 x]
      _ = _ := TT_ext fun i => by
          show inv (vol g1 g2 g3) * (vol x g2 g3 * g1.1 i + vol g1 x g3 * g2.1 i + vol g1 g2 x * g3.1 i) =
            inv (vol g1 g2 g3) * vol x g2 g3 * g1.1 i + inv (vol g1 g2 g3) * vol g1 x g3 * g2.1 i +
            inv (vol g1 g2 g3) * vol g1 g2 x * g3.1 i
          rw [left_distrib, left_distrib, mul_assoc, mul_assoc, mul_assoc]
  · have v1 : vol (comb a1 a2 a3 g1 g2 g3) g2 g3 = a1 * vol g1 g2 g3 := by
      unfold comb
      rw [vol_add1, vol_add1, vol_smul1, vol_smul1, vol_smul1, vol_rep12, vol_rep13, mul_zero,
        mul_zero, add_zero, add_zero]
    have v2 : vol g1 (comb a1 a2 a3 g1 g2 g3) g3 = a2 * vol g1 g2 g3 := by
      unfold comb
      rw [vol_add2, vol_add2, vol_smul2, vol_smul2, vol_smul2, vol_rep12, vol_rep23, mul_zero,
        mul_zero, zero_add, add_zero]
    have v3 : vol g1 g2 (comb a1 a2 a3 g1 g2 g3) = a3 * vol g1 g2 g3 := by
      unfold comb
      rw [vol_add3, vol_add3, vol_smul3, vol_smul3, vol_smul3, vol_rep13, vol_rep23, mul_zero,
        mul_zero, zero_add, zero_add]
    have z2 : vol g1 zeroT g3 = 𝟘 := by rw [vol_cyc, vol_zero1]
    have z3 : vol g1 g2 zeroT = 𝟘 := by rw [vol_cyc2, vol_zero1]
    rw [hz] at v1 v2 v3
    exact ⟨eq_zero_of_mul_eq_zero_left h (by rw [mul_comm]; exact v1.symm.trans (vol_zero1 g2 g3)),
      eq_zero_of_mul_eq_zero_left h (by rw [mul_comm]; exact v2.symm.trans z2),
      eq_zero_of_mul_eq_zero_left h (by rw [mul_comm]; exact v3.symm.trans z3)⟩

/-! ## The dual (inverse) volume form on `T*` -/

/-- The inverse volume form on `T*` (determinant of dual coordinates). -/
def volD (α β γ : TD) : QStar :=
  det3 (cl α t3a) (cl α t3b) (cl α t3c) (cl β t3a) (cl β t3b) (cl β t3c) (cl γ t3a) (cl γ t3b) (cl γ t3c)

theorem volD_basis : volD fDa fDb fDc = 𝟙 := by
  unfold volD fDa fDb fDc
  rw [cl_mkD_a, cl_mkD_b, cl_mkD_c, cl_mkD_a, cl_mkD_b, cl_mkD_c, cl_mkD_a, cl_mkD_b, cl_mkD_c]
  exact det3_id

/-- `vol` on the basis times `volD` on the dual basis is `1`: the normalisations are inverse. -/
theorem vol_volD_inverse : vol (fT t3a) (fT t3b) (fT t3c) * volD fDa fDb fDc = 𝟙 := by
  rw [vol_basis, volD_basis, one_mul]

/-- **Pairing determinant** `det[αᵢ(xⱼ)] = volD(α₁, α₂, α₃) · vol(x₁, x₂, x₃)`: the duality
forces the inverse normalisation of `volD`. -/
theorem pair_det (α β γ : TD) (x y z : TT) :
    det3 (α.fn x) (α.fn y) (α.fn z) (β.fn x) (β.fn y) (β.fn z) (γ.fn x) (γ.fn y) (γ.fn z) =
    volD α β γ * vol x y z := by
  rw [evalD α x, evalD α y, evalD α z, evalD β x, evalD β y, evalD β z, evalD γ x, evalD γ y,
    evalD γ z]
  exact pair_det3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ## The two cross products -/

/-- `crossTT : T × T → T*`, `crossTT x y (z) = vol(x, y, z)`. -/
def crossTT (x y : TT) : TD where
  fn := fun z => vol x y z
  map_add := fun z z' => vol_add3 x y z z'
  map_smul := fun c z => vol_smul3 c x y z

/-- `crossDD : T* × T* → T`, the vector with coordinates the cofactors of the dual coordinates. -/
def crossDD (α β : TD) : TT :=
  mkT (crs (cl α t3b) (cl α t3c) (cl β t3b) (cl β t3c)) (crs (cl α t3c) (cl α t3a) (cl β t3c) (cl β t3a))
    (crs (cl α t3a) (cl α t3b) (cl β t3a) (cl β t3b))

theorem crossTT_eval (x y z : TT) : (crossTT x y).fn z = vol x y z := rfl

/-- **Dual-evaluation identity** `γ(crossDD α β) = volD(α, β, γ)`. -/
theorem crossDD_eval (α β γ : TD) : γ.fn (crossDD α β) = volD α β γ := by
  rw [evalD]
  unfold crossDD
  rw [cx_mkT_a, cx_mkT_b, cx_mkT_c]
  exact dot3_cross _ _ _ _ _ _ _ _ _

theorem dot3_e1' (q1 q2 q3 : QStar) : dot3 𝟙 𝟘 𝟘 q1 q2 q3 = q1 := by
  rw [dot3_comm]; exact dot3_e1 q1 q2 q3
theorem dot3_e2' (q1 q2 q3 : QStar) : dot3 𝟘 𝟙 𝟘 q1 q2 q3 = q2 := by
  rw [dot3_comm]; exact dot3_e2 q1 q2 q3
theorem dot3_e3' (q1 q2 q3 : QStar) : dot3 𝟘 𝟘 𝟙 q1 q2 q3 = q3 := by
  rw [dot3_comm]; exact dot3_e3 q1 q2 q3

/-- `crossDD α β` is the **unique** vector with `γ(t) = volD(α, β, γ)` for all `γ`. -/
theorem crossDD_unique (α β : TD) (t : TT) (h : ∀ γ, γ.fn t = volD α β γ) : t = crossDD α β := by
  have e : ∀ γ : TD, γ.fn t = γ.fn (crossDD α β) := fun γ => by rw [h, crossDD_eval]
  apply TT_ext_cx
  · have := e fDa
    rw [evalD, evalD] at this
    unfold fDa at this
    rw [cl_mkD_a, cl_mkD_b, cl_mkD_c, dot3_e1' , dot3_e1'] at this
    exact this
  · have := e fDb
    rw [evalD, evalD] at this
    unfold fDb at this
    rw [cl_mkD_a, cl_mkD_b, cl_mkD_c, dot3_e2', dot3_e2'] at this
    exact this
  · have := e fDc
    rw [evalD, evalD] at this
    unfold fDc at this
    rw [cl_mkD_a, cl_mkD_b, cl_mkD_c, dot3_e3', dot3_e3'] at this
    exact this

theorem cl_crossTT_a (x y : TT) : cl (crossTT x y) t3a = crs (cx x t3b) (cx x t3c) (cx y t3b) (cx y t3c) := by
  show vol x y (fT t3a) = _
  unfold vol
  rw [cx_fT_aa, cx_fT_ab, cx_fT_ac]
  exact det3_e1 _ _ _ _ _ _

theorem cl_crossTT_b (x y : TT) : cl (crossTT x y) t3b = crs (cx x t3c) (cx x t3a) (cx y t3c) (cx y t3a) := by
  show vol x y (fT t3b) = _
  unfold vol
  rw [cx_fT_ba, cx_fT_bb, cx_fT_bc]
  exact det3_e2 _ _ _ _ _ _

theorem cl_crossTT_c (x y : TT) : cl (crossTT x y) t3c = crs (cx x t3a) (cx x t3b) (cx y t3a) (cx y t3b) := by
  show vol x y (fT t3c) = _
  unfold vol
  rw [cx_fT_ca, cx_fT_cb, cx_fT_cc]
  exact det3_e3 _ _ _ _ _ _

/-- Antisymmetry and vanishing on repeated arguments. -/
theorem crossTT_antisymm (x y : TT) : crossTT y x = negD (crossTT x y) :=
  TD_ext fun z => vol_swap12 y x z

theorem crossTT_self (x : TT) : crossTT x x = zeroD := TD_ext fun z => vol_rep12 x z

theorem crossDD_antisymm (α β : TD) : crossDD β α = negT (crossDD α β) := by
  apply TT_ext_cx
  · show cx (crossDD β α) t3a = -cx (crossDD α β) t3a
    unfold crossDD
    rw [cx_mkT_a, cx_mkT_a]
    exact crs_anti _ _ _ _
  · show cx (crossDD β α) t3b = -cx (crossDD α β) t3b
    unfold crossDD
    rw [cx_mkT_b, cx_mkT_b]
    exact crs_anti _ _ _ _
  · show cx (crossDD β α) t3c = -cx (crossDD α β) t3c
    unfold crossDD
    rw [cx_mkT_c, cx_mkT_c]
    exact crs_anti _ _ _ _

theorem crossDD_self (α : TD) : crossDD α α = zeroT := by
  apply TT_ext_cx
  · show cx (crossDD α α) t3a = 𝟘
    unfold crossDD
    rw [cx_mkT_a]
    exact crs_self _ _
  · show cx (crossDD α α) t3b = 𝟘
    unfold crossDD
    rw [cx_mkT_b]
    exact crs_self _ _
  · show cx (crossDD α α) t3c = 𝟘
    unfold crossDD
    rw [cx_mkT_c]
    exact crs_self _ _

/-- Bilinearity (first argument; the second follows by antisymmetry). -/
theorem crossTT_add (x x' y : TT) : crossTT (addT x x') y = addD (crossTT x y) (crossTT x' y) :=
  TD_ext fun z => vol_add1 x x' y z

theorem crossTT_smul (c : QStar) (x y : TT) : crossTT (smulT c x) y = smulD c (crossTT x y) :=
  TD_ext fun z => vol_smul1 c x y z

theorem crossDD_add (α α' β : TD) : crossDD (addD α α') β = addT (crossDD α β) (crossDD α' β) := by
  symm
  apply crossDD_unique
  intro γ
  rw [γ.map_add, crossDD_eval, crossDD_eval]
  unfold volD
  rw [det3_cyc (K := QStar), det3_cyc (K := QStar) (cl α' t3a), ← det3_add3]
  exact (det3_cyc _ _ _ _ _ _ _ _ _).symm

theorem crossDD_smul (c : QStar) (α β : TD) : crossDD (smulD c α) β = smulT c (crossDD α β) := by
  symm
  apply crossDD_unique
  intro γ
  rw [γ.map_smul, crossDD_eval]
  unfold volD
  rw [det3_cyc (K := QStar), ← det3_smul3]
  exact (det3_cyc _ _ _ _ _ _ _ _ _).symm

/-- Orthogonality: `crossTT x y` kills `x` and `y`; `α`, `β` kill `crossDD α β`. -/
theorem crossTT_orth (x y : TT) : (crossTT x y).fn x = 𝟘 ∧ (crossTT x y).fn y = 𝟘 :=
  ⟨vol_rep13 x y, vol_rep23 x y⟩

theorem crossDD_orth (α β : TD) : α.fn (crossDD α β) = 𝟘 ∧ β.fn (crossDD α β) = 𝟘 := by
  rw [crossDD_eval, crossDD_eval]
  constructor
  · unfold volD
    rw [det3_cyc (K := QStar), det3_cyc (K := QStar)]
    exact det3_rep _ _ _ _ _ _
  · unfold volD
    rw [det3_cyc (K := QStar)]
    exact det3_rep _ _ _ _ _ _

/-- **Binet–Cauchy** for the two cross products:
`(crossTT x y)(crossDD α β) = α(x) β(y) − α(y) β(x)`. -/
theorem cross_binet (x y : TT) (α β : TD) :
    (crossTT x y).fn (crossDD α β) = α.fn x * β.fn y + -(α.fn y * β.fn x) := by
  rw [evalD, cl_crossTT_a, cl_crossTT_b, cl_crossTT_c, evalD α x, evalD β y, evalD α y, evalD β x]
  unfold crossDD
  rw [cx_mkT_a, cx_mkT_b, cx_mkT_c]
  exact binet3 _ _ _ _ _ _ _ _ _ _ _ _

/-! ## The oriented Zorn product -/

/-- **The oriented Zorn product on `Z₄`.** -/
def zmul (z w : Z4) : Z4 :=
  ⟨z.a * w.a + w.al.fn z.x,
   addT (addT (smulT z.a w.x) (smulT w.d z.x)) (negT (crossDD z.al w.al)),
   addD (addD (smulD w.a z.al) (smulD z.d w.al)) (crossTT z.x w.x),
   z.d * w.d + z.al.fn w.x⟩

/-- The scaled family: `crossTT` scaled by `lam`, `crossDD` by `mu`. -/
def zmulSZ (lam mu : QStar) (z w : Z4) : Z4 :=
  ⟨z.a * w.a + w.al.fn z.x,
   addT (addT (smulT z.a w.x) (smulT w.d z.x)) (negT (smulT mu (crossDD z.al w.al))),
   addD (addD (smulD w.a z.al) (smulD z.d w.al)) (smulD lam (crossTT z.x w.x)),
   z.d * w.d + z.al.fn w.x⟩

/-- **Coordinates of the product are Zorn's vector-matrix product.** -/
theorem toZ8_zmul (z w : Z4) : toZ8 (zmul z w) = zmulG (toZ8 z) (toZ8 w) := by
  apply z8_ext
  · show z.a * w.a + w.al.fn z.x = _
    rw [evalD]
    rfl
  · show z.a * cx w.x t3a + w.d * cx z.x t3a + -cx (crossDD z.al w.al) t3a = _
    unfold crossDD
    rw [cx_mkT_a]
    rfl
  · show z.a * cx w.x t3b + w.d * cx z.x t3b + -cx (crossDD z.al w.al) t3b = _
    unfold crossDD
    rw [cx_mkT_b]
    rfl
  · show z.a * cx w.x t3c + w.d * cx z.x t3c + -cx (crossDD z.al w.al) t3c = _
    unfold crossDD
    rw [cx_mkT_c]
    rfl
  · show w.a * cl z.al t3a + z.d * cl w.al t3a + cl (crossTT z.x w.x) t3a = _
    rw [cl_crossTT_a]
    rfl
  · show w.a * cl z.al t3b + z.d * cl w.al t3b + cl (crossTT z.x w.x) t3b = _
    rw [cl_crossTT_b]
    rfl
  · show w.a * cl z.al t3c + z.d * cl w.al t3c + cl (crossTT z.x w.x) t3c = _
    rw [cl_crossTT_c]
    rfl
  · show z.d * w.d + z.al.fn w.x = _
    rw [evalD]
    rfl

theorem toZ8_zmulSZ (lam mu : QStar) (z w : Z4) :
    toZ8 (zmulSZ lam mu z w) = zmulS lam mu (toZ8 z) (toZ8 w) := by
  apply z8_ext
  · show z.a * w.a + w.al.fn z.x = _
    rw [evalD]
    rfl
  · show z.a * cx w.x t3a + w.d * cx z.x t3a + -(mu * cx (crossDD z.al w.al) t3a) = _
    unfold crossDD
    rw [cx_mkT_a]
    rfl
  · show z.a * cx w.x t3b + w.d * cx z.x t3b + -(mu * cx (crossDD z.al w.al) t3b) = _
    unfold crossDD
    rw [cx_mkT_b]
    rfl
  · show z.a * cx w.x t3c + w.d * cx z.x t3c + -(mu * cx (crossDD z.al w.al) t3c) = _
    unfold crossDD
    rw [cx_mkT_c]
    rfl
  · show w.a * cl z.al t3a + z.d * cl w.al t3a + lam * cl (crossTT z.x w.x) t3a = _
    rw [cl_crossTT_a]
    rfl
  · show w.a * cl z.al t3b + z.d * cl w.al t3b + lam * cl (crossTT z.x w.x) t3b = _
    rw [cl_crossTT_b]
    rfl
  · show w.a * cl z.al t3c + z.d * cl w.al t3c + lam * cl (crossTT z.x w.x) t3c = _
    rw [cl_crossTT_c]
    rfl
  · show z.d * w.d + z.al.fn w.x = _
    rw [evalD]
    rfl

end Zorn
end LocalStar
end
