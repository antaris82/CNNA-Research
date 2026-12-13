module

public import LocalStar.ZornProperties

@[expose] public section

/-!
# Task 34, Phase D — the transverse metric, the normalised cross product and a quaternion product
on `QStar × T`

**Carrier and metric.**  `T = TT = {x : CV four | Σ x = 0}` (the existing transverse carrier) with
the existing coordinate dot product `g_T(x, y) = dot x y` (`gT`).  In the existing difference basis
`fT` the Gram matrix is `I₃ + J₃` with determinant `4` (`gT_fT_gram`, `fT_gram_det`) while
`Zorn.vol (fT a, fT b, fT c) = 1` (`vol_basis`).

**A rational orthonormal frame.**  The Hadamard vectors `u₁ = (1,−1,1,−1)/2`, `u₂ = (1,−1,−1,1)/2`,
`u₃ = (1,1,−1,−1)/2` (coordinates on `q1..q4`) lie in `T` and are `g_T`-orthonormal (`uT_gram`).
The coordinates `pc_k x = g_T(x, u_k)` are integral in the `fT` coordinates
(`pc1 = −(c_a + c_c)`, `pc2 = −(c_a + c_b)`, `pc3 = −(c_b + c_c)`); `ofP` is the inverse
(`pc_ofP`, `ofP_pc`), `g_T(x, y) = Σ pc_k x · pc_k y` (`gT_pc`) and
`det(pc x, pc y, pc z) = −2 · vol(x, y, z)` (`det_pc_vol`): **metric volume = 2·vol up to
orientation**.

**Normalised cross product.**  For an explicitly specified orientation sign `σ` (`σ = 1`: the
orientation of `vol`; `σ = −1`: the opposite one), `crossO σ` is characterised by
`g_T(crossO σ x y, z) = σ · 2 · vol(x, y, z)` (`gT_crossO`).  The naive candidate
`flat⁻¹(crossTT x y)` (`crossNaive`, `flat_crossNaive`) is **half** of it (`crossNaive_eq`).

**Product** (`qmul σ`): `(a, x)(b, y) = (ab − g_T(x, y), a y + b x + crossO σ x y)` on the existing
product type `QStar × TT`.  Through the linear bijection `toH` onto Hamilton coordinates
(`toH_qmul`, `toH_injective`) the product is the generic coordinate product `hmulS (−σ)`, whose
identities are kernel-checked polynomial identities (`PolyId`):
* the **exact associativity defect** of the scaled family:
  `assoc_s(q, r, t) = (s² − 1)·(0, (x·y) z − (y·z) x)` (`hmulS_assoc_defect`), and the norm defect
  `N(q r) = N(q) N(r) + (s² − 1)(|x|²|y|² − (x·y)²)` (`normH_defect`);
* for `σ² = 1`: associativity (`qmul_assoc`), two-sided unit (`qmul_one_left/right`),
  distributivity (`qmul_add_left/right`), conjugation (`qmul_qconj`, `qconj_qmul_anti`), the
  positive norm `a² + g_T(x,x)` (`qnorm`) and its multiplicativity (`qnorm_qmul`), anisotropy and
  absence of zero divisors (`qnorm_eq_zero`, `qmul_no_zero_divisors`);
* noncommutativity (`qmul_noncomm`), the two orientations give different products
  (`qmul_orientations_differ`) related by `θ(a, x) = (a, −x)` (`qtheta_qmul`);
* the naive normalisation fails: its associator at an explicit triple is nonzero
  (`qmulNaive_not_assoc`), with defect factor `(1/2)² − 1 ≠ 0`.

**Scalar-square form** `QS(q) = scalar(q q) = a² − g_T(x,x)` (`qs_eq`, the same for both
orientations, `qs_orientation`), polarisation `bqs` (`qs_add`), nondegeneracy (`bqs_nondegenerate`),
the orthogonal frame `(1,0), (0,u_k)` with values `1, −1, −1, −1` (`bqs_frame`) and the sign
pattern `(1, 3)`: positive on `(1, 0)`, negative definite on `0 × T` (`qs_signature`, `qs_frame`).  `QS` is not
the positive norm (`qs_ne_qnorm`).

**Controls (D4).**  Left multiplication by the pure unit `e₁ = (0, u₁)` squares to `−1` on the
four-dimensional carrier (`left_e1_sq`) but leaves `0 × T` (`left_e1_not_pure`), and the induced map
`x ↦ crossO σ u₁ x` on `T` does not square to `−1` (`cross_u1_not_complex`), consistently with
`no_complex_T4`.  The Zorn algebra (`zmul`, eight-dimensional, nonassociative with zero divisors:
`assoc_witness`, `zero_divisors`) is **not** this associative division product
(`zorn_vs_quaternion`).  Conjugation by `q` and by `−q` coincide (`conjAct_neg`) while `q ≠ −q`
(`qneg_ne`): the sign of a lift is not visible in its conjugation action.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Quat

open Zorn PolyId

/-! ## Generic Hamilton coordinates with a scale parameter -/

/-- Coordinates `(a; x₁, x₂, x₃)`. -/
structure H4 (α : Type) where
  a : α
  x1 : α
  x2 : α
  x3 : α

section Generic

variable {α : Type} [Add α] [Mul α] [Neg α]

/-- The product with the cross product scaled by `s`:
`(a, x)(b, y) = (ab − x·y, a y + b x + s · x × y)`. -/
def hmulS (s : α) (q r : H4 α) : H4 α :=
  ⟨q.a * r.a + -dot3 q.x1 q.x2 q.x3 r.x1 r.x2 r.x3,
   q.a * r.x1 + r.a * q.x1 + s * crs q.x2 q.x3 r.x2 r.x3,
   q.a * r.x2 + r.a * q.x2 + s * crs q.x3 q.x1 r.x3 r.x1,
   q.a * r.x3 + r.a * q.x3 + s * crs q.x1 q.x2 r.x1 r.x2⟩

def normH (q : H4 α) : α := q.a * q.a + dot3 q.x1 q.x2 q.x3 q.x1 q.x2 q.x3

/-- `(a, x) ↦ (a, −x)`: conjugation (an anti-automorphism) and, as a linear map, also the
orientation-reversing isomorphism `θ`. -/
def conjH (q : H4 α) : H4 α := ⟨q.a, -q.x1, -q.x2, -q.x3⟩

def addH (q r : H4 α) : H4 α := ⟨q.a + r.a, q.x1 + r.x1, q.x2 + r.x2, q.x3 + r.x3⟩
def negH (q : H4 α) : H4 α := ⟨-q.a, -q.x1, -q.x2, -q.x3⟩
def smulH (c : α) (q : H4 α) : H4 α := ⟨c * q.a, c * q.x1, c * q.x2, c * q.x3⟩

/-- Direction of the associativity defect: `(0, (x·y) z − (y·z) x)`. -/
def defH (zr : α) (q r t : H4 α) : H4 α :=
  ⟨zr, dot3 q.x1 q.x2 q.x3 r.x1 r.x2 r.x3 * t.x1 + -(dot3 r.x1 r.x2 r.x3 t.x1 t.x2 t.x3 * q.x1),
   dot3 q.x1 q.x2 q.x3 r.x1 r.x2 r.x3 * t.x2 + -(dot3 r.x1 r.x2 r.x3 t.x1 t.x2 t.x3 * q.x2),
   dot3 q.x1 q.x2 q.x3 r.x1 r.x2 r.x3 * t.x3 + -(dot3 r.x1 r.x2 r.x3 t.x1 t.x2 t.x3 * q.x3)⟩

/-- Lagrange term `|x|²|y|² − (x·y)²`. -/
def lagrH (q r : H4 α) : α :=
  dot3 q.x1 q.x2 q.x3 q.x1 q.x2 q.x3 * dot3 r.x1 r.x2 r.x3 r.x1 r.x2 r.x3 +
    -(dot3 q.x1 q.x2 q.x3 r.x1 r.x2 r.x3 * dot3 q.x1 q.x2 q.x3 r.x1 r.x2 r.x3)

end Generic

/-! ### Symbolic certificates -/

def symH (k : TreeN) : H4 PE := ⟨PE.var k, PE.var (vs k), PE.var (vs (vs k)), PE.var (vs (vs (vs k)))⟩

def sQ : H4 PE := symH i0
def sR : H4 PE := symH i4
def sT : H4 PE := symH i8
def sS : PE := PE.var i12

def checkH (q r : H4 PE) : Bool :=
  polyCheck q.a r.a && polyCheck q.x1 r.x1 && polyCheck q.x2 r.x2 && polyCheck q.x3 r.x3

def oneHP : H4 PE := ⟨PE.one, PE.zero, PE.zero, PE.zero⟩
def e1P : H4 PE := ⟨PE.zero, PE.one, PE.zero, PE.zero⟩
def e2P : H4 PE := ⟨PE.zero, PE.zero, PE.one, PE.zero⟩

theorem c_assoc : checkH (addH (hmulS sS (hmulS sS sQ sR) sT) (negH (hmulS sS sQ (hmulS sS sR sT))))
    (smulH (sS * sS + -PE.one) (defH PE.zero sQ sR sT)) = true := by decide +kernel
theorem c_norm : polyCheck (normH (hmulS sS sQ sR))
    (normH sQ * normH sR + (sS * sS + -PE.one) * lagrH sQ sR) = true := by decide +kernel
theorem c_unitL : checkH (hmulS sS oneHP sQ) sQ = true := by decide +kernel
theorem c_unitR : checkH (hmulS sS sQ oneHP) sQ = true := by decide +kernel
theorem c_distL : checkH (hmulS sS sQ (addH sR sT)) (addH (hmulS sS sQ sR) (hmulS sS sQ sT)) = true := by
  decide +kernel
theorem c_distR : checkH (hmulS sS (addH sQ sR) sT) (addH (hmulS sS sQ sT) (hmulS sS sR sT)) = true := by
  decide +kernel
theorem c_conj : checkH (hmulS sS sQ (conjH sQ)) ⟨normH sQ, PE.zero, PE.zero, PE.zero⟩ = true := by
  decide +kernel
theorem c_conjL : checkH (hmulS sS (conjH sQ) sQ) ⟨normH sQ, PE.zero, PE.zero, PE.zero⟩ = true := by
  decide +kernel
theorem c_anti : checkH (conjH (hmulS sS sQ sR)) (hmulS sS (conjH sR) (conjH sQ)) = true := by
  decide +kernel
theorem c_theta : checkH (conjH (hmulS sS sQ sR)) (hmulS (-sS) (conjH sQ) (conjH sR)) = true := by
  decide +kernel
theorem c_e12 : checkH (hmulS sS e1P e2P) ⟨PE.zero, PE.zero, PE.zero, sS⟩ = true := by decide +kernel
theorem c_e21 : checkH (hmulS sS e2P e1P) ⟨PE.zero, PE.zero, PE.zero, -sS⟩ = true := by decide +kernel
theorem c_naive : checkH (hmulS sS (hmulS sS e1P e2P) e2P) ⟨PE.zero, -(sS * sS), PE.zero, PE.zero⟩ = true := by
  decide +kernel
theorem c_naive' : checkH (hmulS sS e1P (hmulS sS e2P e2P)) ⟨PE.zero, -PE.one, PE.zero, PE.zero⟩ = true := by
  decide +kernel
theorem c_negconj : checkH (hmulS sS (hmulS sS (negH sQ) sR) (conjH (negH sQ)))
    (hmulS sS (hmulS sS sQ sR) (conjH sQ)) = true := by decide +kernel

/-! ### Transfer to commutative rings -/

section Transfer

variable {K : Type} [CRing K]

def evH (ρ : TreeN → K) (q : H4 PE) : H4 K := ⟨q.a.eval ρ, q.x1.eval ρ, q.x2.eval ρ, q.x3.eval ρ⟩

def toLH (q : H4 K) : List K := [q.a, q.x1, q.x2, q.x3]

omit [CRing K] in
theorem h4_ext {q r : H4 K} (ha : q.a = r.a) (h1 : q.x1 = r.x1) (h2 : q.x2 = r.x2) (h3 : q.x3 = r.x3) :
    q = r := by
  cases q
  cases r
  cases ha; cases h1; cases h2; cases h3
  rfl

theorem eqH_of_check (ρ : TreeN → K) {q r : H4 PE} (h : checkH q r = true) : evH ρ q = evH ρ r := by
  unfold checkH at h
  have e := Bool.and_eq_true_iff.mp h
  have e1 := Bool.and_eq_true_iff.mp e.1
  have e2 := Bool.and_eq_true_iff.mp e1.1
  exact h4_ext (polyCheck_sound ρ e2.1) (polyCheck_sound ρ e2.2) (polyCheck_sound ρ e1.2)
    (polyCheck_sound ρ e.2)

/-- The valuation of the symbolic tuples `sQ, sR, sT` and the scale `sS`. -/
def val3 (q r t : H4 K) (s : K) : TreeN → K := lookup (toLH q ++ (toLH r ++ (toLH t ++ [s])))

theorem hmulS_assoc_defect (s : K) (q r t : H4 K) :
    addH (hmulS s (hmulS s q r) t) (negH (hmulS s q (hmulS s r t))) =
      smulH (s * s + -𝟙) (defH 𝟘 q r t) :=
  eqH_of_check (val3 q r t s) c_assoc

theorem normH_defect (s : K) (q r : H4 K) :
    normH (hmulS s q r) = normH q * normH r + (s * s + -𝟙) * lagrH q r :=
  polyCheck_sound (val3 q r r s) c_norm

theorem hmulS_assoc {s : K} (hs : s * s = 𝟙) (q r t : H4 K) :
    hmulS s (hmulS s q r) t = hmulS s q (hmulS s r t) := by
  have h := hmulS_assoc_defect s q r t
  rw [hs, add_neg_cancel] at h
  have ha := congrArg H4.a h
  have h1 := congrArg H4.x1 h
  have h2 := congrArg H4.x2 h
  have h3 := congrArg H4.x3 h
  exact h4_ext ((sub_eq_zero_iff _ _).mp (ha.trans (zero_mul _)))
    ((sub_eq_zero_iff _ _).mp (h1.trans (zero_mul _))) ((sub_eq_zero_iff _ _).mp (h2.trans (zero_mul _)))
    ((sub_eq_zero_iff _ _).mp (h3.trans (zero_mul _)))

theorem normH_mul {s : K} (hs : s * s = 𝟙) (q r : H4 K) : normH (hmulS s q r) = normH q * normH r := by
  rw [normH_defect, hs, add_neg_cancel, zero_mul, add_zero]

end Transfer

/-! ## The transverse carrier: metric, orthonormal coordinates, volume normalisation -/

/-- `g_T(x, y)`: the existing coordinate dot product on `T`. -/
def gT (x y : TT) : QStar := dot x.1 y.1

/-- `1/2`. -/
def h2 : QStar := inv (𝟙 + 𝟙)

theorem h2_add : h2 + h2 = 𝟙 := by
  have e : h2 * (𝟙 + 𝟙) = h2 + h2 := by rw [left_distrib, mul_one]
  rw [← e, mul_comm]
  exact inv_mul_self two_ne_zero'

theorem half2 {a v : QStar} (h : a = (h2 + h2) * v) : a = v := by
  rw [h2_add, one_mul] at h
  exact h

theorem add_nonneg3 {x y : QStar} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x + y :=
  le_trans hx (le_add_of_nonneg_right hy)

/-- Orthonormal coordinates `pc_k x = g_T(x, u_k)` (Hadamard frame), in the `fT` coordinates. -/
def pc1 (x : TT) : QStar := -(cx x t3a + cx x t3c)
def pc2 (x : TT) : QStar := -(cx x t3a + cx x t3b)
def pc3 (x : TT) : QStar := -(cx x t3b + cx x t3c)

/-- The inverse: the vector of `T` with orthonormal coordinates `(v₁, v₂, v₃)`. -/
def ofP (v1 v2 v3 : QStar) : TT :=
  mkT (h2 * (-v1 + -v2 + v3)) (h2 * (v1 + -v2 + -v3)) (h2 * (-v1 + v2 + -v3))

theorem c_pc1 : polyCheck (-(vv i3 * (-vv i0 + -vv i1 + vv i2) + vv i3 * (-vv i0 + vv i1 + -vv i2)))
    ((vv i3 + vv i3) * vv i0) = true := by decide +kernel
theorem c_pc2 : polyCheck (-(vv i3 * (-vv i0 + -vv i1 + vv i2) + vv i3 * (vv i0 + -vv i1 + -vv i2)))
    ((vv i3 + vv i3) * vv i1) = true := by decide +kernel
theorem c_pc3 : polyCheck (-(vv i3 * (vv i0 + -vv i1 + -vv i2) + vv i3 * (-vv i0 + vv i1 + -vv i2)))
    ((vv i3 + vv i3) * vv i2) = true := by decide +kernel

theorem pc1_ofP (v1 v2 v3 : QStar) : pc1 (ofP v1 v2 v3) = v1 := by
  unfold pc1 ofP
  rw [cx_mkT_a, cx_mkT_c]
  have e := polyCheck_sound (lookup [v1, v2, v3, h2]) c_pc1
  exact half2 e

theorem pc2_ofP (v1 v2 v3 : QStar) : pc2 (ofP v1 v2 v3) = v2 := by
  unfold pc2 ofP
  rw [cx_mkT_a, cx_mkT_b]
  have e := polyCheck_sound (lookup [v1, v2, v3, h2]) c_pc2
  exact half2 e

theorem pc3_ofP (v1 v2 v3 : QStar) : pc3 (ofP v1 v2 v3) = v3 := by
  unfold pc3 ofP
  rw [cx_mkT_b, cx_mkT_c]
  have e := polyCheck_sound (lookup [v1, v2, v3, h2]) c_pc3
  exact half2 e

theorem c_ofa : polyCheck (vv i3 * (-(-(vv i0 + vv i2)) + -(-(vv i0 + vv i1)) + -(vv i1 + vv i2)))
    ((vv i3 + vv i3) * vv i0) = true := by decide +kernel
theorem c_ofb : polyCheck (vv i3 * (-(vv i0 + vv i2) + -(-(vv i0 + vv i1)) + -(-(vv i1 + vv i2))))
    ((vv i3 + vv i3) * vv i1) = true := by decide +kernel
theorem c_ofc : polyCheck (vv i3 * (-(-(vv i0 + vv i2)) + -(vv i0 + vv i1) + -(-(vv i1 + vv i2))))
    ((vv i3 + vv i3) * vv i2) = true := by decide +kernel

/-- `ofP ∘ pc = id`. -/
theorem ofP_pc (x : TT) : ofP (pc1 x) (pc2 x) (pc3 x) = x := by
  apply TT_ext_cx
  · unfold ofP pc1 pc2 pc3
    rw [cx_mkT_a]
    have e := polyCheck_sound (lookup [cx x t3a, cx x t3b, cx x t3c, h2]) c_ofa
    exact half2 e
  · unfold ofP pc1 pc2 pc3
    rw [cx_mkT_b]
    have e := polyCheck_sound (lookup [cx x t3a, cx x t3b, cx x t3c, h2]) c_ofb
    exact half2 e
  · unfold ofP pc1 pc2 pc3
    rw [cx_mkT_c]
    have e := polyCheck_sound (lookup [cx x t3a, cx x t3b, cx x t3c, h2]) c_ofc
    exact half2 e

theorem pc_ext {x y : TT} (h1 : pc1 x = pc1 y) (h2' : pc2 x = pc2 y) (h3 : pc3 x = pc3 y) : x = y := by
  rw [← ofP_pc x, ← ofP_pc y, h1, h2', h3]

theorem cx_addT (x y : TT) (j : Child three) : cx (addT x y) j = cx x j + cx y j := rfl
theorem cx_smulT (c : QStar) (x : TT) (j : Child three) : cx (smulT c x) j = c * cx x j := rfl
theorem cx_negT (x : TT) (j : Child three) : cx (negT x) j = -cx x j := rfl
theorem cx_zeroT (j : Child three) : cx zeroT j = 𝟘 := rfl

theorem c_lin : polyCheck (-((vv i0 + vv i2) + (vv i1 + vv i3))) (-(vv i0 + vv i1) + -(vv i2 + vv i3)) = true := by
  decide +kernel
theorem c_smul : polyCheck (-(vv i4 * vv i0 + vv i4 * vv i1)) (vv i4 * -(vv i0 + vv i1)) = true := by
  decide +kernel

theorem pcAdd (a b c d : QStar) : -((a + c) + (b + d)) = -(a + b) + -(c + d) :=
  polyCheck_sound (lookup [a, b, c, d]) c_lin

theorem pcSmul (t a b : QStar) : -(t * a + t * b) = t * -(a + b) :=
  polyCheck_sound (lookup [a, b, 𝟘, 𝟘, t]) c_smul

theorem pc1_add (x y : TT) : pc1 (addT x y) = pc1 x + pc1 y := pcAdd _ _ _ _
theorem pc2_add (x y : TT) : pc2 (addT x y) = pc2 x + pc2 y := pcAdd _ _ _ _
theorem pc3_add (x y : TT) : pc3 (addT x y) = pc3 x + pc3 y := pcAdd _ _ _ _
theorem pc1_smul (c : QStar) (x : TT) : pc1 (smulT c x) = c * pc1 x := pcSmul _ _ _
theorem pc2_smul (c : QStar) (x : TT) : pc2 (smulT c x) = c * pc2 x := pcSmul _ _ _
theorem pc3_smul (c : QStar) (x : TT) : pc3 (smulT c x) = c * pc3 x := pcSmul _ _ _
theorem pc1_neg (x : TT) : pc1 (negT x) = -pc1 x := by
  show -(-cx x t3a + -cx x t3c) = -(-(cx x t3a + cx x t3c))
  rw [← neg_add]
theorem pc2_neg (x : TT) : pc2 (negT x) = -pc2 x := by
  show -(-cx x t3a + -cx x t3b) = -(-(cx x t3a + cx x t3b))
  rw [← neg_add]
theorem pc3_neg (x : TT) : pc3 (negT x) = -pc3 x := by
  show -(-cx x t3b + -cx x t3c) = -(-(cx x t3b + cx x t3c))
  rw [← neg_add]
theorem pc1_zero : pc1 zeroT = 𝟘 := by
  show -((𝟘 : QStar) + 𝟘) = 𝟘
  rw [add_zero, neg_zero]
theorem pc2_zero : pc2 zeroT = 𝟘 := pc1_zero
theorem pc3_zero : pc3 zeroT = 𝟘 := pc1_zero

theorem shift_a : Child.shift UnitChild.only t3a = q2 := rfl
theorem shift_b : Child.shift UnitChild.only t3b = q3 := rfl
theorem shift_c : Child.shift UnitChild.only t3c = q4 := rfl

/-- The first coordinate of `x ∈ T`: `x(q1) = −(c_a + c_b + c_c)`. -/
theorem TT_q1 (x : TT) : x.1 q1 = -(cx x t3a + cx x t3b + cx x t3c) := by
  have hs : 𝟘 + x.1 q1 + x.1 q2 + x.1 q3 + x.1 q4 = 𝟘 := x.2
  rw [zero_add, add_assoc (x.1 q1) (x.1 q2) (x.1 q3), add_assoc (x.1 q1) (x.1 q2 + x.1 q3)] at hs
  exact add_eq_zero_iff_eq_neg hs

theorem c_gT : polyCheck (PE.zero + -(vv i0 + vv i1 + vv i2) * -(vv i3 + vv i4 + vv i5) + vv i0 * vv i3 +
      vv i1 * vv i4 + vv i2 * vv i5)
    (dot3 (-(vv i0 + vv i2)) (-(vv i0 + vv i1)) (-(vv i1 + vv i2))
      (-(vv i3 + vv i5)) (-(vv i3 + vv i4)) (-(vv i4 + vv i5))) = true := by decide +kernel

/-- **D1.** `g_T` in orthonormal coordinates: `g_T(x, y) = Σ pc_k x · pc_k y`. -/
theorem gT_pc (x y : TT) : gT x y = dot3 (pc1 x) (pc2 x) (pc3 x) (pc1 y) (pc2 y) (pc3 y) := by
  show 𝟘 + x.1 q1 * y.1 q1 + x.1 q2 * y.1 q2 + x.1 q3 * y.1 q3 + x.1 q4 * y.1 q4 = _
  rw [TT_q1 x, TT_q1 y]
  exact polyCheck_sound (lookup [cx x t3a, cx x t3b, cx x t3c, cx y t3a, cx y t3b, cx y t3c]) c_gT

theorem gT_symm (x y : TT) : gT x y = gT y x := dot_comm _ _

/-- **D1.** `g_T` is positive definite on `T`. -/
theorem gT_self_nonneg (x : TT) : 𝟘 ≤ gT x x := by
  rw [gT_pc]
  unfold dot3
  exact add_nonneg3 (add_nonneg3 (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem sum3_sq_zero {a b c : QStar} (h : a * a + b * b + c * c = 𝟘) : a = 𝟘 ∧ b = 𝟘 ∧ c = 𝟘 := by
  have ha := mul_self_nonneg a
  have hb := mul_self_nonneg b
  have hc := mul_self_nonneg c
  have hab : 𝟘 ≤ a * a + b * b := add_nonneg3 ha hb
  have hc0 : c * c = 𝟘 := le_antisymm (by
    have := le_add_of_nonneg_right (x := c * c) hab
    rw [add_comm, h] at this
    exact this) hc
  have hab0 : a * a + b * b = 𝟘 := by rw [hc0, add_zero] at h; exact h
  have hb0 : b * b = 𝟘 := le_antisymm (by
    have := le_add_of_nonneg_right (x := b * b) ha
    rw [add_comm, hab0] at this
    exact this) hb
  have ha0 : a * a = 𝟘 := by rw [hb0, add_zero] at hab0; exact hab0
  exact ⟨eq_zero_of_mul_self_eq_zero ha0, eq_zero_of_mul_self_eq_zero hb0, eq_zero_of_mul_self_eq_zero hc0⟩

theorem gT_self_eq_zero {x : TT} (h : gT x x = 𝟘) : x = zeroT := by
  rw [gT_pc] at h
  obtain ⟨h1, h2', h3⟩ := sum3_sq_zero h
  exact pc_ext (h1.trans pc1_zero.symm) (h2'.trans pc2_zero.symm) (h3.trans pc3_zero.symm)

theorem c_det : polyCheck (det3 (-(vv i0 + vv i2)) (-(vv i0 + vv i1)) (-(vv i1 + vv i2))
      (-(vv i3 + vv i5)) (-(vv i3 + vv i4)) (-(vv i4 + vv i5))
      (-(vv i6 + vv i8)) (-(vv i6 + vv i7)) (-(vv i7 + vv i8)))
    (-((PE.one + PE.one) * det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8))) =
    true := by decide +kernel

/-- **D1. Volume normalisation**: the orthonormal-coordinate determinant is `−2 · vol`. -/
theorem det_pc_vol (x y z : TT) :
    det3 (pc1 x) (pc2 x) (pc3 x) (pc1 y) (pc2 y) (pc3 y) (pc1 z) (pc2 z) (pc3 z) = -((𝟙 + 𝟙) * vol x y z) :=
  polyCheck_sound (lookup [cx x t3a, cx x t3b, cx x t3c, cx y t3a, cx y t3b, cx y t3c,
    cx z t3a, cx z t3b, cx z t3c]) c_det

/-- The Hadamard frame `u_k = ofP δ_k`. -/
def u1 : TT := ofP 𝟙 𝟘 𝟘
def u2 : TT := ofP 𝟘 𝟙 𝟘
def u3 : TT := ofP 𝟘 𝟘 𝟙

theorem dot3_101 (a b c : QStar) : dot3 𝟙 𝟘 𝟘 a b c = a := dot3_e1' a b c
theorem dot3_010 (a b c : QStar) : dot3 𝟘 𝟙 𝟘 a b c = b := dot3_e2' a b c
theorem dot3_001 (a b c : QStar) : dot3 𝟘 𝟘 𝟙 a b c = c := dot3_e3' a b c

/-- **D1.** The Hadamard frame is `g_T`-orthonormal (Gram `I₃`, determinant `1`). -/
theorem uT_gram :
    gT u1 u1 = 𝟙 ∧ gT u2 u2 = 𝟙 ∧ gT u3 u3 = 𝟙 ∧ gT u1 u2 = 𝟘 ∧ gT u1 u3 = 𝟘 ∧ gT u2 u3 = 𝟘 := by
  unfold u1 u2 u3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [gT_pc, pc1_ofP, pc2_ofP, pc3_ofP]; try rw [pc1_ofP, pc2_ofP, pc3_ofP])
  · exact dot3_101 _ _ _
  · exact dot3_010 _ _ _
  · exact dot3_001 _ _ _
  · exact dot3_101 _ _ _
  · exact dot3_101 _ _ _
  · exact dot3_010 _ _ _

/-- The orthonormal coordinates are the pairings with the frame. -/
theorem pc_gT (x : TT) : pc1 x = gT x u1 ∧ pc2 x = gT x u2 ∧ pc3 x = gT x u3 := by
  unfold u1 u2 u3
  refine ⟨?_, ?_, ?_⟩ <;> rw [gT_pc, pc1_ofP, pc2_ofP, pc3_ofP, dot3_comm]
  · exact (dot3_101 _ _ _).symm
  · exact (dot3_010 _ _ _).symm
  · exact (dot3_001 _ _ _).symm



/-! ### The difference basis `fT`: Gram `I₃ + J₃`, determinant `4`, versus `vol = 1` -/

theorem c_gTcx : polyCheck (PE.zero + -(vv i0 + vv i1 + vv i2) * -(vv i3 + vv i4 + vv i5) + vv i0 * vv i3 +
      vv i1 * vv i4 + vv i2 * vv i5)
    ((vv i0 + vv i1 + vv i2) * (vv i3 + vv i4 + vv i5) + dot3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5)) =
    true := by decide +kernel

/-- `g_T` in the `fT` coordinates: `g_T(x, y) = (Σ c x)(Σ c y) + Σ c x · c y` (Gram `I₃ + J₃`). -/
theorem gT_cx (x y : TT) : gT x y = (cx x t3a + cx x t3b + cx x t3c) * (cx y t3a + cx y t3b + cx y t3c) +
    dot3 (cx x t3a) (cx x t3b) (cx x t3c) (cx y t3a) (cx y t3b) (cx y t3c) := by
  show 𝟘 + x.1 q1 * y.1 q1 + x.1 q2 * y.1 q2 + x.1 q3 * y.1 q3 + x.1 q4 * y.1 q4 = _
  rw [TT_q1 x, TT_q1 y]
  exact polyCheck_sound (lookup [cx x t3a, cx x t3b, cx x t3c, cx y t3a, cx y t3b, cx y t3c]) c_gTcx


theorem gT_fT_aa : gT (fT t3a) (fT t3a) = (𝟙 + 𝟙) := by
  have e : ((𝟙 : QStar) + 𝟘 + 𝟘) * (𝟙 + 𝟘 + 𝟘) + dot3 𝟙 𝟘 𝟘 𝟙 𝟘 𝟘 = (𝟙 + 𝟙) :=
    polyCheck_sound (lookup []) (by decide +kernel : polyCheck ((PE.one + PE.zero + PE.zero) * (PE.one + PE.zero + PE.zero) + dot3 (PE.one) (PE.zero) (PE.zero) (PE.one) (PE.zero) (PE.zero)) (PE.one + PE.one) = true)
  rw [gT_cx, cx_fT_aa, cx_fT_ab, cx_fT_ac]
  exact e

theorem gT_fT_ab : gT (fT t3a) (fT t3b) = 𝟙 := by
  have e : ((𝟙 : QStar) + 𝟘 + 𝟘) * (𝟘 + 𝟙 + 𝟘) + dot3 𝟙 𝟘 𝟘 𝟘 𝟙 𝟘 = 𝟙 :=
    polyCheck_sound (lookup []) (by decide +kernel : polyCheck ((PE.one + PE.zero + PE.zero) * (PE.zero + PE.one + PE.zero) + dot3 (PE.one) (PE.zero) (PE.zero) (PE.zero) (PE.one) (PE.zero)) PE.one = true)
  rw [gT_cx, cx_fT_aa, cx_fT_ab, cx_fT_ac, cx_fT_ba, cx_fT_bb, cx_fT_bc]
  exact e

theorem gT_fT_ac : gT (fT t3a) (fT t3c) = 𝟙 := by
  have e : ((𝟙 : QStar) + 𝟘 + 𝟘) * (𝟘 + 𝟘 + 𝟙) + dot3 𝟙 𝟘 𝟘 𝟘 𝟘 𝟙 = 𝟙 :=
    polyCheck_sound (lookup []) (by decide +kernel : polyCheck ((PE.one + PE.zero + PE.zero) * (PE.zero + PE.zero + PE.one) + dot3 (PE.one) (PE.zero) (PE.zero) (PE.zero) (PE.zero) (PE.one)) PE.one = true)
  rw [gT_cx, cx_fT_aa, cx_fT_ab, cx_fT_ac, cx_fT_ca, cx_fT_cb, cx_fT_cc]
  exact e

theorem gT_fT_bb : gT (fT t3b) (fT t3b) = (𝟙 + 𝟙) := by
  have e : ((𝟘 : QStar) + 𝟙 + 𝟘) * (𝟘 + 𝟙 + 𝟘) + dot3 𝟘 𝟙 𝟘 𝟘 𝟙 𝟘 = (𝟙 + 𝟙) :=
    polyCheck_sound (lookup []) (by decide +kernel : polyCheck ((PE.zero + PE.one + PE.zero) * (PE.zero + PE.one + PE.zero) + dot3 (PE.zero) (PE.one) (PE.zero) (PE.zero) (PE.one) (PE.zero)) (PE.one + PE.one) = true)
  rw [gT_cx, cx_fT_ba, cx_fT_bb, cx_fT_bc]
  exact e

theorem gT_fT_bc : gT (fT t3b) (fT t3c) = 𝟙 := by
  have e : ((𝟘 : QStar) + 𝟙 + 𝟘) * (𝟘 + 𝟘 + 𝟙) + dot3 𝟘 𝟙 𝟘 𝟘 𝟘 𝟙 = 𝟙 :=
    polyCheck_sound (lookup []) (by decide +kernel : polyCheck ((PE.zero + PE.one + PE.zero) * (PE.zero + PE.zero + PE.one) + dot3 (PE.zero) (PE.one) (PE.zero) (PE.zero) (PE.zero) (PE.one)) PE.one = true)
  rw [gT_cx, cx_fT_ba, cx_fT_bb, cx_fT_bc, cx_fT_ca, cx_fT_cb, cx_fT_cc]
  exact e

theorem gT_fT_cc : gT (fT t3c) (fT t3c) = (𝟙 + 𝟙) := by
  have e : ((𝟘 : QStar) + 𝟘 + 𝟙) * (𝟘 + 𝟘 + 𝟙) + dot3 𝟘 𝟘 𝟙 𝟘 𝟘 𝟙 = (𝟙 + 𝟙) :=
    polyCheck_sound (lookup []) (by decide +kernel : polyCheck ((PE.zero + PE.zero + PE.one) * (PE.zero + PE.zero + PE.one) + dot3 (PE.zero) (PE.zero) (PE.one) (PE.zero) (PE.zero) (PE.one)) (PE.one + PE.one) = true)
  rw [gT_cx, cx_fT_ca, cx_fT_cb, cx_fT_cc]
  exact e

/-- **D1.** The Gram determinant of the difference basis is `4` (while `vol(fT) = 1`). -/
theorem fT_gram_det :
    det3 (gT (fT t3a) (fT t3a)) (gT (fT t3a) (fT t3b)) (gT (fT t3a) (fT t3c))
      (gT (fT t3b) (fT t3a)) (gT (fT t3b) (fT t3b)) (gT (fT t3b) (fT t3c))
      (gT (fT t3c) (fT t3a)) (gT (fT t3c) (fT t3b)) (gT (fT t3c) (fT t3c)) = (𝟙 + 𝟙) * (𝟙 + 𝟙) ∧
    vol (fT t3a) (fT t3b) (fT t3c) = 𝟙 := by
  refine ⟨?_, vol_basis⟩
  rw [gT_symm (fT t3b) (fT t3a), gT_symm (fT t3c) (fT t3a), gT_symm (fT t3c) (fT t3b),
    gT_fT_aa, gT_fT_bb, gT_fT_cc, gT_fT_ab, gT_fT_ac, gT_fT_bc]
  exact polyCheck_sound (lookup []) (by decide +kernel :
    polyCheck (det3 (PE.one + PE.one) PE.one PE.one PE.one (PE.one + PE.one) PE.one PE.one PE.one (PE.one + PE.one))
      ((PE.one + PE.one) * (PE.one + PE.one)) = true)

/-- **D1. Metric volume = 2·vol**: the orthonormal frame `u` has `vol(u₁, u₂, u₃) = −1/2`, i.e. the
`g_T`-unit volume is `2 |vol|`. -/
theorem vol_frame : (𝟙 + 𝟙) * vol u1 u2 u3 = -𝟙 := by
  have e := det_pc_vol u1 u2 u3
  unfold u1 u2 u3 at e
  rw [pc1_ofP, pc2_ofP, pc3_ofP, pc1_ofP, pc2_ofP, pc3_ofP, pc1_ofP, pc2_ofP, pc3_ofP] at e
  have d : det3 (𝟙 : QStar) 𝟘 𝟘 𝟘 𝟙 𝟘 𝟘 𝟘 𝟙 = 𝟙 := polyCheck_sound (lookup []) (by decide +kernel :
    polyCheck (det3 PE.one PE.zero PE.zero PE.zero PE.one PE.zero PE.zero PE.zero PE.one) PE.one = true)
  rw [d] at e
  unfold u1 u2 u3
  rw [← neg_neg ((𝟙 + 𝟙) * vol (ofP 𝟙 𝟘 𝟘) (ofP 𝟘 𝟙 𝟘) (ofP 𝟘 𝟘 𝟙)), ← e]

/-! ## The normalised cross product (explicit orientation sign `σ`) -/

/-- The cross product for the orientation sign `σ`, in orthonormal coordinates
`pc(crossO σ x y) = −σ · (pc x × pc y)`. -/
def crossO (σ : QStar) (x y : TT) : TT :=
  ofP ((-σ) * crs (pc2 x) (pc3 x) (pc2 y) (pc3 y)) ((-σ) * crs (pc3 x) (pc1 x) (pc3 y) (pc1 y))
    ((-σ) * crs (pc1 x) (pc2 x) (pc1 y) (pc2 y))

theorem c_dotcrs : polyCheck (dot3 (vv i9 * crs (vv i1) (vv i2) (vv i4) (vv i5))
      (vv i9 * crs (vv i2) (vv i0) (vv i5) (vv i3)) (vv i9 * crs (vv i0) (vv i1) (vv i3) (vv i4))
      (vv i6) (vv i7) (vv i8))
    (vv i9 * det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8)) = true := by
  decide +kernel

theorem gT_ofP (v1 v2 v3 : QStar) (z : TT) : gT (ofP v1 v2 v3) z = dot3 v1 v2 v3 (pc1 z) (pc2 z) (pc3 z) := by
  rw [gT_pc, pc1_ofP, pc2_ofP, pc3_ofP]

/-- **D2. Normalisation of the cross product**: `g_T(crossO σ x y, z) = σ · 2 · vol(x, y, z)`. -/
theorem gT_crossO (σ : QStar) (x y z : TT) : gT (crossO σ x y) z = σ * ((𝟙 + 𝟙) * vol x y z) := by
  unfold crossO
  rw [gT_ofP]
  have e : dot3 ((-σ) * crs (pc2 x) (pc3 x) (pc2 y) (pc3 y)) ((-σ) * crs (pc3 x) (pc1 x) (pc3 y) (pc1 y))
      ((-σ) * crs (pc1 x) (pc2 x) (pc1 y) (pc2 y)) (pc1 z) (pc2 z) (pc3 z) =
      (-σ) * det3 (pc1 x) (pc2 x) (pc3 x) (pc1 y) (pc2 y) (pc3 y) (pc1 z) (pc2 z) (pc3 z) :=
    polyCheck_sound (lookup [pc1 x, pc2 x, pc3 x, pc1 y, pc2 y, pc3 y, pc1 z, pc2 z, pc3 z, -σ]) c_dotcrs
  rw [e, det_pc_vol, neg_mul_neg]

/-- The naive candidate `flat⁻¹ (crossTT x y)`: the vector with `g_T(·, z) = vol(x, y, z)`. -/
def crossNaive (x y : TT) : TT := crossO h2 x y

theorem h2_two : h2 * (𝟙 + 𝟙) = 𝟙 := by
  unfold h2
  rw [mul_comm]
  exact inv_mul_self two_ne_zero'

/-- `flat (crossNaive x y) = crossTT x y`. -/
theorem flat_crossNaive (x y z : TT) : (flat (crossNaive x y)).fn z = (crossTT x y).fn z := by
  show gT (crossO h2 x y) z = vol x y z
  rw [gT_crossO, ← mul_assoc, h2_two, one_mul]

/-- `crossNaive x y` is the unique vector representing `crossTT x y` through `flat`. -/
theorem crossNaive_unique (x y t : TT) (h : ∀ z, (flat t).fn z = (crossTT x y).fn z) :
    t = crossNaive x y := by
  have hz : ∀ z, gT t z = gT (crossNaive x y) z := fun z =>
    (h z).trans (flat_crossNaive x y z).symm
  obtain ⟨e1, e2, e3⟩ := pc_gT t
  obtain ⟨f1, f2, f3⟩ := pc_gT (crossNaive x y)
  exact pc_ext (e1.trans ((hz u1).trans f1.symm)) (e2.trans ((hz u2).trans f2.symm))
    (e3.trans ((hz u3).trans f3.symm))

theorem c_half : polyCheck ((-vv i1) * vv i0) (vv i1 * ((-PE.one) * vv i0)) = true := by decide +kernel

/-- **D1/D2. The naive cross product is half of the unit-normalised one** (`σ = 1`). -/
theorem crossNaive_eq (x y : TT) : crossNaive x y = smulT h2 (crossO 𝟙 x y) := by
  unfold crossNaive crossO
  apply pc_ext
  · rw [pc1_smul, pc1_ofP, pc1_ofP]
    exact polyCheck_sound (lookup [crs (pc2 x) (pc3 x) (pc2 y) (pc3 y), h2]) c_half
  · rw [pc2_smul, pc2_ofP, pc2_ofP]
    exact polyCheck_sound (lookup [crs (pc3 x) (pc1 x) (pc3 y) (pc1 y), h2]) c_half
  · rw [pc3_smul, pc3_ofP, pc3_ofP]
    exact polyCheck_sound (lookup [crs (pc1 x) (pc2 x) (pc1 y) (pc2 y), h2]) c_half

/-! ## The product on `QStar × T` -/

/-- **D2.** `(a, x)(b, y) = (ab − g_T(x, y), a y + b x + crossO σ x y)`. -/
def qmul (σ : QStar) (q r : QStar × TT) : QStar × TT :=
  (q.1 * r.1 + -gT q.2 r.2, addT (addT (smulT q.1 r.2) (smulT r.1 q.2)) (crossO σ q.2 r.2))

/-- The naive normalisation: the product built with `crossNaive = crossO (1/2)`. -/
def qmulNaive (q r : QStar × TT) : QStar × TT :=
  (q.1 * r.1 + -gT q.2 r.2, addT (addT (smulT q.1 r.2) (smulT r.1 q.2)) (crossNaive q.2 r.2))

theorem qmulNaive_eq : qmulNaive = qmul h2 := rfl

def qone : QStar × TT := (𝟙, zeroT)
def qzero : QStar × TT := (𝟘, zeroT)
def qadd (q r : QStar × TT) : QStar × TT := (q.1 + r.1, addT q.2 r.2)
def qneg (q : QStar × TT) : QStar × TT := (-q.1, negT q.2)
def qconj (q : QStar × TT) : QStar × TT := (q.1, negT q.2)
/-- The positive quadratic norm `a² + g_T(x, x)`. -/
def qnorm (q : QStar × TT) : QStar := q.1 * q.1 + gT q.2 q.2

/-- Hamilton coordinates `(a; pc₁ x, pc₂ x, pc₃ x)`. -/
def toH (q : QStar × TT) : H4 QStar := ⟨q.1, pc1 q.2, pc2 q.2, pc3 q.2⟩
def ofH (h : H4 QStar) : QStar × TT := (h.a, ofP h.x1 h.x2 h.x3)

theorem ofH_toH (q : QStar × TT) : ofH (toH q) = q := by
  show (q.1, ofP (pc1 q.2) (pc2 q.2) (pc3 q.2)) = q
  rw [ofP_pc]

theorem toH_ofH (h : H4 QStar) : toH (ofH h) = h := by
  show (⟨h.a, pc1 (ofP h.x1 h.x2 h.x3), pc2 (ofP h.x1 h.x2 h.x3), pc3 (ofP h.x1 h.x2 h.x3)⟩ : H4 QStar) = h
  rw [pc1_ofP, pc2_ofP, pc3_ofP]

theorem toH_injective {q r : QStar × TT} (h : toH q = toH r) : q = r := by
  rw [← ofH_toH q, ← ofH_toH r, h]

/-- **Transfer**: in Hamilton coordinates `qmul σ` is the coordinate product `hmulS (−σ)`. -/
theorem toH_qmul (σ : QStar) (q r : QStar × TT) : toH (qmul σ q r) = hmulS (-σ) (toH q) (toH r) := by
  unfold qmul toH crossO
  rw [pc1_add, pc1_add, pc1_smul, pc1_smul, pc1_ofP, pc2_add, pc2_add, pc2_smul, pc2_smul, pc2_ofP,
    pc3_add, pc3_add, pc3_smul, pc3_smul, pc3_ofP, gT_pc]
  rfl

theorem toH_qone : toH qone = ⟨𝟙, 𝟘, 𝟘, 𝟘⟩ := by
  show (⟨𝟙, pc1 zeroT, pc2 zeroT, pc3 zeroT⟩ : H4 QStar) = _
  rw [pc1_zero, pc2_zero, pc3_zero]

theorem toH_qadd (q r : QStar × TT) : toH (qadd q r) = addH (toH q) (toH r) := by
  show (⟨q.1 + r.1, pc1 (addT q.2 r.2), pc2 (addT q.2 r.2), pc3 (addT q.2 r.2)⟩ : H4 QStar) = _
  rw [pc1_add, pc2_add, pc3_add]
  rfl

theorem toH_qconj (q : QStar × TT) : toH (qconj q) = conjH (toH q) := by
  show (⟨q.1, pc1 (negT q.2), pc2 (negT q.2), pc3 (negT q.2)⟩ : H4 QStar) = _
  rw [pc1_neg, pc2_neg, pc3_neg]
  rfl

theorem toH_qneg (q : QStar × TT) : toH (qneg q) = negH (toH q) := by
  show (⟨-q.1, pc1 (negT q.2), pc2 (negT q.2), pc3 (negT q.2)⟩ : H4 QStar) = _
  rw [pc1_neg, pc2_neg, pc3_neg]
  rfl

theorem qnorm_normH (q : QStar × TT) : qnorm q = normH (toH q) := by
  unfold qnorm
  rw [gT_pc]
  rfl

theorem neg_sq_one {σ : QStar} (hσ : σ * σ = 𝟙) : (-σ) * (-σ) = 𝟙 := by
  rw [neg_mul_neg]
  exact hσ

section Generic2
variable {K : Type} [CRing K]

theorem hmulS_one_left (s : K) (q : H4 K) : hmulS s ⟨𝟙, 𝟘, 𝟘, 𝟘⟩ q = q := eqH_of_check (val3 q q q s) c_unitL
theorem hmulS_one_right (s : K) (q : H4 K) : hmulS s q ⟨𝟙, 𝟘, 𝟘, 𝟘⟩ = q := eqH_of_check (val3 q q q s) c_unitR
theorem hmulS_add_left (s : K) (q r t : H4 K) : hmulS s q (addH r t) = addH (hmulS s q r) (hmulS s q t) :=
  eqH_of_check (val3 q r t s) c_distL
theorem hmulS_add_right (s : K) (q r t : H4 K) : hmulS s (addH q r) t = addH (hmulS s q t) (hmulS s r t) :=
  eqH_of_check (val3 q r t s) c_distR
theorem hmulS_conj (s : K) (q : H4 K) : hmulS s q (conjH q) = ⟨normH q, 𝟘, 𝟘, 𝟘⟩ :=
  eqH_of_check (val3 q q q s) c_conj
theorem hmulS_conjL (s : K) (q : H4 K) : hmulS s (conjH q) q = ⟨normH q, 𝟘, 𝟘, 𝟘⟩ :=
  eqH_of_check (val3 q q q s) c_conjL
theorem hmulS_anti (s : K) (q r : H4 K) : conjH (hmulS s q r) = hmulS s (conjH r) (conjH q) :=
  eqH_of_check (val3 q r r s) c_anti
theorem hmulS_theta (s : K) (q r : H4 K) : conjH (hmulS s q r) = hmulS (-s) (conjH q) (conjH r) :=
  eqH_of_check (val3 q r r s) c_theta
theorem hmulS_negconj (s : K) (q r : H4 K) :
    hmulS s (hmulS s (negH q) r) (conjH (negH q)) = hmulS s (hmulS s q r) (conjH q) :=
  eqH_of_check (val3 q r r s) c_negconj

end Generic2

/-- **D2. Associativity** for either orientation (`σ² = 1`). -/
theorem qmul_assoc {σ : QStar} (hσ : σ * σ = 𝟙) (q r t : QStar × TT) :
    qmul σ (qmul σ q r) t = qmul σ q (qmul σ r t) := by
  apply toH_injective
  rw [toH_qmul, toH_qmul, toH_qmul, toH_qmul]
  exact hmulS_assoc (neg_sq_one hσ) _ _ _

theorem qmul_one_left (σ : QStar) (q : QStar × TT) : qmul σ qone q = q := by
  apply toH_injective
  rw [toH_qmul, toH_qone]
  exact hmulS_one_left _ _

theorem qmul_one_right (σ : QStar) (q : QStar × TT) : qmul σ q qone = q := by
  apply toH_injective
  rw [toH_qmul, toH_qone]
  exact hmulS_one_right _ _

theorem qmul_add_left (σ : QStar) (q r t : QStar × TT) :
    qmul σ q (qadd r t) = qadd (qmul σ q r) (qmul σ q t) := by
  apply toH_injective
  rw [toH_qmul, toH_qadd, toH_qadd, toH_qmul, toH_qmul]
  exact hmulS_add_left _ _ _ _

theorem qmul_add_right (σ : QStar) (q r t : QStar × TT) :
    qmul σ (qadd q r) t = qadd (qmul σ q t) (qmul σ r t) := by
  apply toH_injective
  rw [toH_qmul, toH_qadd, toH_qadd, toH_qmul, toH_qmul]
  exact hmulS_add_right _ _ _ _

theorem toH_scalar (c : QStar) : toH (c, zeroT) = ⟨c, 𝟘, 𝟘, 𝟘⟩ := by
  show (⟨c, pc1 zeroT, pc2 zeroT, pc3 zeroT⟩ : H4 QStar) = _
  rw [pc1_zero, pc2_zero, pc3_zero]

/-- **D2. Conjugation**: `q q̄ = q̄ q = (N(q), 0)` with the positive norm `N(a, x) = a² + g_T(x, x)`. -/
theorem qmul_qconj (σ : QStar) (q : QStar × TT) :
    qmul σ q (qconj q) = (qnorm q, zeroT) ∧ qmul σ (qconj q) q = (qnorm q, zeroT) := by
  refine ⟨toH_injective ?_, toH_injective ?_⟩
  · rw [toH_qmul, toH_qconj, toH_scalar, qnorm_normH]
    exact hmulS_conj _ _
  · rw [toH_qmul, toH_qconj, toH_scalar, qnorm_normH]
    exact hmulS_conjL _ _

theorem qconj_qmul_anti (σ : QStar) (q r : QStar × TT) :
    qconj (qmul σ q r) = qmul σ (qconj r) (qconj q) := by
  apply toH_injective
  rw [toH_qconj, toH_qmul, toH_qmul, toH_qconj, toH_qconj]
  exact hmulS_anti _ _ _

/-- **D2. Norm multiplicativity** (`σ² = 1`). -/
theorem qnorm_qmul {σ : QStar} (hσ : σ * σ = 𝟙) (q r : QStar × TT) :
    qnorm (qmul σ q r) = qnorm q * qnorm r := by
  rw [qnorm_normH, qnorm_normH, qnorm_normH, toH_qmul]
  exact normH_mul (neg_sq_one hσ) _ _

theorem qnorm_nonneg (q : QStar × TT) : 𝟘 ≤ qnorm q := add_nonneg3 (mul_self_nonneg _) (gT_self_nonneg _)

theorem sum2_zero {x y : QStar} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) (h : x + y = 𝟘) : x = 𝟘 ∧ y = 𝟘 := by
  have hx0 : x = 𝟘 := le_antisymm (by
    have := le_add_of_nonneg_right (x := x) hy
    rw [h] at this
    exact this) hx
  rw [hx0, zero_add] at h
  exact ⟨hx0, h⟩

/-- **D2. Anisotropy** of the positive norm. -/
theorem qnorm_eq_zero {q : QStar × TT} (h : qnorm q = 𝟘) : q = qzero := by
  obtain ⟨h1, h2'⟩ := sum2_zero (mul_self_nonneg _) (gT_self_nonneg _) h
  have ha := eq_zero_of_mul_self_eq_zero h1
  have hx := gT_self_eq_zero h2'
  show q = (𝟘, zeroT)
  rw [← ha, ← hx]

theorem qnorm_qzero : qnorm qzero = 𝟘 := by
  show (𝟘 : QStar) * 𝟘 + gT zeroT zeroT = 𝟘
  rw [gT_pc, pc1_zero, mul_zero, zero_add]
  show (𝟘 : QStar) * 𝟘 + 𝟘 * 𝟘 + 𝟘 * 𝟘 = 𝟘
  rw [mul_zero, add_zero, add_zero]

/-- **D2. No zero divisors** (`σ² = 1`). -/
theorem qmul_no_zero_divisors {σ : QStar} (hσ : σ * σ = 𝟙) {q r : QStar × TT} (hq : q ≠ qzero)
    (hr : r ≠ qzero) : qmul σ q r ≠ qzero := by
  intro h
  have hn := qnorm_qmul hσ q r
  rw [h, qnorm_qzero] at hn
  have hq' : qnorm q ≠ 𝟘 := fun e => hq (qnorm_eq_zero e)
  exact hr (qnorm_eq_zero (eq_zero_of_mul_eq_zero_left hq' hn.symm))

/-- The pure units `e_k = (0, u_k)`. -/
def e1 : QStar × TT := (𝟘, u1)
def e2 : QStar × TT := (𝟘, u2)

theorem toH_e1 : toH e1 = ⟨𝟘, 𝟙, 𝟘, 𝟘⟩ := by
  show (⟨𝟘, pc1 u1, pc2 u1, pc3 u1⟩ : H4 QStar) = _
  unfold u1
  rw [pc1_ofP, pc2_ofP, pc3_ofP]

theorem toH_e2 : toH e2 = ⟨𝟘, 𝟘, 𝟙, 𝟘⟩ := by
  show (⟨𝟘, pc1 u2, pc2 u2, pc3 u2⟩ : H4 QStar) = _
  unfold u2
  rw [pc1_ofP, pc2_ofP, pc3_ofP]

theorem qmul_e1_e2 (σ : QStar) : toH (qmul σ e1 e2) = ⟨𝟘, 𝟘, 𝟘, -σ⟩ := by
  rw [toH_qmul, toH_e1, toH_e2]
  exact eqH_of_check (lookup [𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, -σ]) c_e12

theorem qmul_e2_e1 (σ : QStar) : toH (qmul σ e2 e1) = ⟨𝟘, 𝟘, 𝟘, σ⟩ := by
  rw [toH_qmul, toH_e1, toH_e2]
  have e : hmulS (-σ) (⟨𝟘, 𝟘, 𝟙, 𝟘⟩ : H4 QStar) ⟨𝟘, 𝟙, 𝟘, 𝟘⟩ = ⟨𝟘, 𝟘, 𝟘, -(-σ)⟩ :=
    eqH_of_check (lookup [𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, -σ]) c_e21
  rw [neg_neg] at e
  exact e

theorem eq_zero_of_eq_neg {σ : QStar} (h : σ = -σ) : σ = 𝟘 := by
  have e : σ * (𝟙 + 𝟙) = 𝟘 := by
    rw [left_distrib, mul_one]
    calc σ + σ = σ + -σ := by rw [← h]
      _ = 𝟘 := add_neg_cancel σ
  exact eq_zero_of_mul_eq_zero_left two_ne_zero' (by rw [mul_comm]; exact e)

theorem ne_neg_self {σ : QStar} (hσ : σ ≠ 𝟘) : σ ≠ -σ := fun h => hσ (eq_zero_of_eq_neg h)

theorem ne_zero_of_sq_one {σ : QStar} (hσ : σ * σ = 𝟙) : σ ≠ 𝟘 := by
  intro h
  rw [h, zero_mul] at hσ
  exact zero_ne_one hσ

/-- **D2. Noncommutativity** (either orientation): `e₁ e₂ ≠ e₂ e₁`. -/
theorem qmul_noncomm {σ : QStar} (hσ : σ * σ = 𝟙) : qmul σ e1 e2 ≠ qmul σ e2 e1 := by
  intro h
  have e := congrArg toH h
  rw [qmul_e1_e2, qmul_e2_e1] at e
  exact ne_neg_self (ne_zero_of_sq_one hσ) (congrArg H4.x3 e).symm

/-- **D2. The two orientations give different products.** -/
theorem qmul_orientations_differ : qmul 𝟙 e1 e2 ≠ qmul (-𝟙) e1 e2 := by
  intro h
  have e := congrArg toH h
  rw [qmul_e1_e2, qmul_e1_e2, neg_neg] at e
  exact ne_neg_self one_ne_zero' (congrArg H4.x3 e).symm

/-- **D2. Orientation reversal**: `θ(a, x) = (a, −x)` intertwines the two products. -/
theorem qtheta_qmul (σ : QStar) (q r : QStar × TT) :
    qconj (qmul σ q r) = qmul (-σ) (qconj q) (qconj r) := by
  apply toH_injective
  rw [toH_qconj, toH_qmul, toH_qmul, toH_qconj, toH_qconj]
  exact hmulS_theta _ _ _

theorem h2_sq_ne_one : h2 * h2 ≠ 𝟙 := by
  intro h
  have e : (h2 * (𝟙 + 𝟙)) * (h2 * (𝟙 + 𝟙)) = (h2 * h2) * (𝟙 + (𝟙 + 𝟙 + 𝟙)) :=
    polyCheck_sound (lookup [h2]) (by decide +kernel :
      polyCheck ((vv i0 * (PE.one + PE.one)) * (vv i0 * (PE.one + PE.one)))
        ((vv i0 * vv i0) * (PE.one + (PE.one + PE.one + PE.one))) = true)
  rw [h2_two, h, one_mul, one_mul] at e
  have hp : (𝟘 : QStar) < 𝟙 + 𝟙 + 𝟙 :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_add_of_nonneg_right zero_le_one)
      (le_add_of_nonneg_right zero_le_one))
  have hl := lt_add_of_pos_right (x := (𝟙 : QStar)) hp
  rw [← e] at hl
  exact lt_irrefl _ hl

/-- **D2. The naive normalisation is not associative**: with `crossNaive = flat⁻¹ ∘ crossTT` the
associator at `(e₁, e₂, e₂)` is nonzero (defect factor `(1/2)² − 1`). -/
theorem qmulNaive_not_assoc : qmulNaive (qmulNaive e1 e2) e2 ≠ qmulNaive e1 (qmulNaive e2 e2) := by
  rw [qmulNaive_eq]
  intro h
  have e := congrArg toH h
  rw [toH_qmul, toH_qmul, toH_qmul, toH_qmul, toH_e1, toH_e2] at e
  have l := eqH_of_check (lookup [𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, -h2]) c_naive
  have r := eqH_of_check (lookup [𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, -h2]) c_naive'
  have ex := congrArg H4.x1 ((l.symm.trans e).trans r)
  have ex' : -((-h2) * (-h2)) = -𝟙 := ex
  rw [neg_mul_neg] at ex'
  exact h2_sq_ne_one (by rw [← neg_neg (h2 * h2), ex', neg_neg])

/-! ## The scalar-square form `QS` -/

/-- `QS(q) = scalar(q q)` for the product of orientation `σ`. -/
def qs (σ : QStar) (q : QStar × TT) : QStar := (qmul σ q q).1

/-- The symmetric bilinear form `bqs(q, r) = ab − g_T(x, y)`. -/
def bqs (q r : QStar × TT) : QStar := q.1 * r.1 + -gT q.2 r.2

/-- **D3.** `QS(a, x) = a² − g_T(x, x)`, read off from the product. -/
theorem qs_eq (σ : QStar) (q : QStar × TT) : qs σ q = q.1 * q.1 + -gT q.2 q.2 := rfl

/-- **D3.** `QS` does not depend on the orientation. -/
theorem qs_orientation (q : QStar × TT) : qs 𝟙 q = qs (-𝟙) q := rfl

theorem bqs_symm (q r : QStar × TT) : bqs q r = bqs r q := by
  unfold bqs
  rw [mul_comm, gT_symm]

/-- `bqs` is the symmetrised scalar part of the product: `2 bqs(q, r) = scalar(q r + r q)`. -/
theorem bqs_scalar (σ : QStar) (q r : QStar × TT) : bqs q r + bqs q r = (qmul σ q r).1 + (qmul σ r q).1 := by
  show bqs q r + bqs q r = bqs q r + bqs r q
  rw [bqs_symm r q]

theorem gT_add_left (x y z : TT) : gT (addT x y) z = gT x z + gT y z := by
  rw [gT_pc, gT_pc, gT_pc, pc1_add, pc2_add, pc3_add]
  exact polyCheck_sound (lookup [pc1 x, pc2 x, pc3 x, pc1 y, pc2 y, pc3 y, pc1 z, pc2 z, pc3 z])
    (by decide +kernel : polyCheck (dot3 (vv i0 + vv i3) (vv i1 + vv i4) (vv i2 + vv i5) (vv i6) (vv i7) (vv i8))
      (dot3 (vv i0) (vv i1) (vv i2) (vv i6) (vv i7) (vv i8) + dot3 (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8))
      = true)

theorem gT_add_right (x y z : TT) : gT z (addT x y) = gT z x + gT z y := by
  rw [gT_symm, gT_add_left, gT_symm x, gT_symm y]

/-- **D3. Polarisation**: `QS(q + r) = QS(q) + QS(r) + 2 bqs(q, r)`. -/
theorem qs_add (σ : QStar) (q r : QStar × TT) :
    qs σ (qadd q r) = qs σ q + qs σ r + (bqs q r + bqs q r) := by
  show (q.1 + r.1) * (q.1 + r.1) + -gT (addT q.2 r.2) (addT q.2 r.2) = _
  rw [gT_add_left, gT_add_right, gT_add_right, gT_symm r.2 q.2]
  unfold qs qmul bqs
  exact polyCheck_sound (lookup [q.1, r.1, gT q.2 q.2, gT q.2 r.2, gT r.2 r.2])
    (by decide +kernel : polyCheck ((vv i0 + vv i1) * (vv i0 + vv i1) + -((vv i2 + vv i3) + (vv i3 + vv i4)))
      (vv i0 * vv i0 + -vv i2 + (vv i1 * vv i1 + -vv i4) + ((vv i0 * vv i1 + -vv i3) + (vv i0 * vv i1 + -vv i3)))
      = true)

theorem gT_zero_right (x : TT) : gT x zeroT = 𝟘 := by
  rw [gT_pc, pc1_zero, pc2_zero, pc3_zero]
  show pc1 x * 𝟘 + pc2 x * 𝟘 + pc3 x * 𝟘 = 𝟘
  rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- **D3. Nondegeneracy** of `bqs`. -/
theorem bqs_nondegenerate {q : QStar × TT} (h : ∀ r, bqs q r = 𝟘) : q = qzero := by
  have h1 := h (𝟙, zeroT)
  have h2' := h (𝟘, q.2)
  unfold bqs at h1 h2'
  rw [mul_one, gT_zero_right, neg_zero, add_zero] at h1
  rw [mul_zero, zero_add] at h2'
  have hx : gT q.2 q.2 = 𝟘 := by rw [← neg_neg (gT q.2 q.2), h2', neg_zero]
  have hx' := gT_self_eq_zero hx
  show q = (𝟘, zeroT)
  rw [← h1, ← hx']

/-- **D3. Orthogonal frame** `f₀ = (1, 0)`, `f_k = (0, u_k)`: Gram `diag(1, −1, −1, −1)`. -/
def fr0 : QStar × TT := (𝟙, zeroT)
def fr1 : QStar × TT := (𝟘, u1)
def fr2 : QStar × TT := (𝟘, u2)
def fr3 : QStar × TT := (𝟘, u3)

theorem bqs_pure (x y : TT) : bqs (𝟘, x) (𝟘, y) = -gT x y := by
  unfold bqs
  rw [mul_zero, zero_add]

theorem bqs_scalar_pure (c : QStar) (y : TT) : bqs (c, zeroT) (𝟘, y) = 𝟘 := by
  unfold bqs
  rw [mul_zero, zero_add, gT_symm, gT_zero_right, neg_zero]

theorem bqs_frame :
    bqs fr0 fr0 = 𝟙 ∧ bqs fr1 fr1 = -𝟙 ∧ bqs fr2 fr2 = -𝟙 ∧ bqs fr3 fr3 = -𝟙 ∧
    bqs fr0 fr1 = 𝟘 ∧ bqs fr0 fr2 = 𝟘 ∧ bqs fr0 fr3 = 𝟘 ∧
    bqs fr1 fr2 = 𝟘 ∧ bqs fr1 fr3 = 𝟘 ∧ bqs fr2 fr3 = 𝟘 := by
  obtain ⟨g11, g22, g33, g12, g13, g23⟩ := uT_gram
  refine ⟨?_, ?_, ?_, ?_, bqs_scalar_pure _ _, bqs_scalar_pure _ _, bqs_scalar_pure _ _, ?_, ?_, ?_⟩
  · show 𝟙 * 𝟙 + -gT zeroT zeroT = 𝟙
    rw [gT_zero_right, neg_zero, add_zero, mul_one]
  · exact (bqs_pure _ _).trans (by rw [g11])
  · exact (bqs_pure _ _).trans (by rw [g22])
  · exact (bqs_pure _ _).trans (by rw [g33])
  · exact (bqs_pure _ _).trans (by rw [g12, neg_zero])
  · exact (bqs_pure _ _).trans (by rw [g13, neg_zero])
  · exact (bqs_pure _ _).trans (by rw [g23, neg_zero])

/-- **D3. Frame coordinates**: `QS(a, x) = a² − pc₁(x)² − pc₂(x)² − pc₃(x)²`. -/
theorem qs_frame (σ : QStar) (q : QStar × TT) :
    qs σ q = q.1 * q.1 + -dot3 (pc1 q.2) (pc2 q.2) (pc3 q.2) (pc1 q.2) (pc2 q.2) (pc3 q.2) := by
  rw [qs_eq, gT_pc]

/-- **D3. Signature `(1, 3)`**: positive on `(1, 0)`, negative definite on the three-dimensional
pure part `0 × T`. -/
theorem qs_signature (σ : QStar) :
    𝟘 < qs σ fr0 ∧ (∀ x : TT, x ≠ zeroT → qs σ (𝟘, x) < 𝟘) := by
  refine ⟨?_, fun x hx => ?_⟩
  · have e : qs σ fr0 = 𝟙 := bqs_frame.1
    rw [e]
    exact zero_lt_one
  · have e : qs σ (𝟘, x) = -gT x x := bqs_pure x x
    rw [e]
    have hpos : 𝟘 < gT x x := lt_of_le_of_ne (gT_self_nonneg x) (fun h => hx (gT_self_eq_zero h.symm))
    have := neg_lt_neg hpos
    rw [neg_zero] at this
    exact this

/-- **D3. `QS` is not the positive norm.** -/
theorem qs_ne_qnorm (σ : QStar) : qs σ fr1 ≠ qnorm fr1 := by
  have e1' : qs σ fr1 = -𝟙 := bqs_frame.2.1
  have e2' : qnorm fr1 = 𝟙 := by
    show (𝟘 : QStar) * 𝟘 + gT u1 u1 = 𝟙
    rw [uT_gram.1, mul_zero, zero_add]
  rw [e1', e2']
  intro h
  exact ne_neg_self one_ne_zero' h.symm

/-! ## Controls (D4) -/

theorem c_e11 : checkH (hmulS sS e1P e1P) ⟨-PE.one, PE.zero, PE.zero, PE.zero⟩ = true := by decide +kernel
theorem c_negone : checkH (hmulS sS ⟨-PE.one, PE.zero, PE.zero, PE.zero⟩ sQ) (negH sQ) = true := by
  decide +kernel

/-- Left multiplication by `e₁` squares to `−1` on the whole four-dimensional carrier. -/
theorem left_e1_sq {σ : QStar} (hσ : σ * σ = 𝟙) (q : QStar × TT) : qmul σ e1 (qmul σ e1 q) = qneg q := by
  rw [← qmul_assoc hσ]
  apply toH_injective
  rw [toH_qmul, toH_qmul, toH_e1, toH_qneg]
  have e : hmulS (-σ) (⟨𝟘, 𝟙, 𝟘, 𝟘⟩ : H4 QStar) ⟨𝟘, 𝟙, 𝟘, 𝟘⟩ = ⟨-𝟙, 𝟘, 𝟘, 𝟘⟩ :=
    eqH_of_check (lookup [𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, -σ]) c_e11
  rw [e]
  exact eqH_of_check (val3 (toH q) (toH q) (toH q) (-σ)) c_negone

/-- … but it does not preserve the pure part `0 × T`: it is not a complex structure on `T`. -/
theorem left_e1_not_pure (σ : QStar) : (qmul σ e1 (𝟘, u1)).1 ≠ 𝟘 := by
  show 𝟘 * 𝟘 + -gT u1 u1 ≠ 𝟘
  rw [uT_gram.1, mul_zero, zero_add]
  intro h
  exact one_ne_zero' (K := QStar) (by rw [← neg_neg (𝟙 : QStar), h, neg_zero])

theorem crossO_self (σ : QStar) (x : TT) : crossO σ x x = zeroT := by
  apply pc_ext
  all_goals unfold crossO
  · rw [pc1_ofP, pc1_zero]
    show (-σ) * (pc2 x * pc3 x + -(pc3 x * pc2 x)) = 𝟘
    rw [mul_comm (pc3 x), add_neg_cancel, mul_zero]
  · rw [pc2_ofP, pc2_zero]
    show (-σ) * (pc3 x * pc1 x + -(pc1 x * pc3 x)) = 𝟘
    rw [mul_comm (pc1 x), add_neg_cancel, mul_zero]
  · rw [pc3_ofP, pc3_zero]
    show (-σ) * (pc1 x * pc2 x + -(pc2 x * pc1 x)) = 𝟘
    rw [mul_comm (pc2 x), add_neg_cancel, mul_zero]

theorem u1_ne_zero : u1 ≠ zeroT := by
  intro h
  have e := uT_gram.1
  rw [h, gT_zero_right] at e
  exact zero_ne_one e

theorem negT_ne_zero {x : TT} (hx : x ≠ zeroT) : negT x ≠ zeroT := by
  intro h
  apply hx
  apply pc_ext
  · rw [pc1_zero, ← neg_neg (pc1 x), ← pc1_neg, h, pc1_zero, neg_zero]
  · rw [pc2_zero, ← neg_neg (pc2 x), ← pc2_neg, h, pc2_zero, neg_zero]
  · rw [pc3_zero, ← neg_neg (pc3 x), ← pc3_neg, h, pc3_zero, neg_zero]

/-- The cross-product map `x ↦ crossO σ u₁ x` on `T` is not a complex structure on `T`. -/
theorem cross_u1_not_complex (σ : QStar) : ¬ ∀ x : TT, crossO σ u1 (crossO σ u1 x) = negT x := by
  intro h
  have e := h u1
  rw [crossO_self] at e
  have e' : crossO σ u1 zeroT = zeroT := by
    apply pc_ext
    all_goals unfold crossO
    · rw [pc1_ofP, pc1_zero, pc2_zero, pc3_zero]
      show (-σ) * (pc2 u1 * 𝟘 + -(pc3 u1 * 𝟘)) = 𝟘
      rw [mul_zero, mul_zero, neg_zero, add_zero, mul_zero]
    · rw [pc2_ofP, pc1_zero, pc2_zero, pc3_zero]
      show (-σ) * (pc3 u1 * 𝟘 + -(pc1 u1 * 𝟘)) = 𝟘
      rw [mul_zero, mul_zero, neg_zero, add_zero, mul_zero]
    · rw [pc3_ofP, pc1_zero, pc2_zero, pc3_zero]
      show (-σ) * (pc1 u1 * 𝟘 + -(pc2 u1 * 𝟘)) = 𝟘
      rw [mul_zero, mul_zero, neg_zero, add_zero, mul_zero]
  rw [e'] at e
  exact negT_ne_zero u1_ne_zero e.symm

/-- **D4. Zorn versus quaternion**: the new product is associative without zero divisors, while
`Zorn.zmul` has a nonzero associator and zero divisors; the two are different algebras. -/
theorem zorn_vs_quaternion {σ : QStar} (hσ : σ * σ = 𝟙) :
    (∀ q r t, qmul σ (qmul σ q r) t = qmul σ q (qmul σ r t)) ∧
    (∀ q r, q ≠ qzero → r ≠ qzero → qmul σ q r ≠ qzero) ∧
    assocZ X1 X2 X3 ≠ zeroZ ∧ (eL ≠ zeroZ ∧ eLs ≠ zeroZ ∧ zmul eL eLs = zeroZ) :=
  ⟨qmul_assoc hσ, fun _ _ hq hr => qmul_no_zero_divisors hσ hq hr, assoc_witness.2, zero_divisors⟩

/-- Conjugation action `r ↦ q r q̄`. -/
def conjAct (σ : QStar) (q r : QStar × TT) : QStar × TT := qmul σ (qmul σ q r) (qconj q)

/-- **Lift-sign control**: `q` and `−q` have the same conjugation action. -/
theorem conjAct_neg (σ : QStar) (q r : QStar × TT) : conjAct σ (qneg q) r = conjAct σ q r := by
  apply toH_injective
  unfold conjAct
  rw [toH_qmul, toH_qmul, toH_qconj, toH_qneg, toH_qmul, toH_qmul, toH_qconj]
  exact hmulS_negconj _ _ _

/-- … while `q ≠ −q` for `q ≠ 0`. -/
theorem qneg_ne {q : QStar × TT} (hq : q ≠ qzero) : qneg q ≠ q := by
  intro h
  apply hq
  have ha : q.1 = 𝟘 := eq_zero_of_eq_neg (congrArg Prod.fst h).symm
  have hx : negT q.2 = q.2 := congrArg Prod.snd h
  have hx' : q.2 = zeroT := by
    apply pc_ext
    · rw [pc1_zero]
      exact eq_zero_of_eq_neg (by rw [← pc1_neg, hx])
    · rw [pc2_zero]
      exact eq_zero_of_eq_neg (by rw [← pc2_neg, hx])
    · rw [pc3_zero]
      exact eq_zero_of_eq_neg (by rw [← pc3_neg, hx])
  show q = (𝟘, zeroT)
  rw [← ha, ← hx']

end Quat
end LocalStar
end
