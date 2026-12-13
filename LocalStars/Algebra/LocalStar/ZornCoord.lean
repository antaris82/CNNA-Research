module

public import LocalStar.PolyIdentity

@[expose] public section

/-!
# Zorn vector-matrix coordinates over an arbitrary commutative ring (Task 14, Stage A/B)

This module is the **coordinate model** of the oriented Zorn product.  An element is an
eight-tuple `z = (a; x₁, x₂, x₃; l₁, l₂, l₃; d)` (`Z8 α`): the scalar `a` (longitudinal slot `L`),
the coordinates `xᵢ` of a transverse vector in an ordered basis of `T`, the coordinates `lᵢ`
of a covector in the dual basis of `T*`, and the scalar `d` (slot `L*`).  With
`x · l = x₁l₁ + x₂l₂ + x₃l₃` and the explicit three-dimensional cross product `×`
(`(p × q)₁ = p₂q₃ − p₃q₂`, cyclically), the product is Zorn's vector-matrix product

`(a, x, α, d)(c, y, β, e) = (ac + β·x, a y + e x − α × β, c α + d β + x × y, d e + α·y)`.

All formulas are written generically over `[Add α] [Mul α] [Neg α]`, so the same definitions
serve the symbolic expressions `PolyId.PE` and every commutative ring; the identities are proved
for every `CRing K` by the kernel-checked certificate `PolyId.polyCheck_sound` (no ring tactic,
no new number system).  The intrinsic carrier built from the four-ary local star
(`LocalStar.ZornCarrier`) is identified with this model by an explicit linear isomorphism.

Proved here (for every commutative ring `K`):
* norm composition `N(zw) = N(z)N(w)` (`normG_mul`);
* two-sided unit, conjugation identities (`zmulG_conj`, `conjG_zmulG`, `conjG_anti`, …);
* left/right alternativity and flexibility (`alt_left`, `alt_right`, `flexible`);
* the **normalisation classification** of the scaled product family `zmulS λ μ`:
  `N(z ·_{λ,μ} w) = N(z)N(w) + (λμ − 1)·Φ(z, w)` (`normS_defect`), so the scale factors of the
  two cross products must be mutually inverse;
* the orientation-reversed product `zmulS (−1) (−1)` is isomorphic to the standard one by the
  explicit map `θ = (a, −x, −α, d)` (`thetaG_mul`);
* derivation identities for trace-zero transverse matrices (`derivG_defect`);
* the 3×3 determinant identities used by the history orientation (`det3_mul`, `cramer3`).
-/

open CSR CRing

namespace LocalStar
namespace Zorn

open PolyId

/-- Coordinate tuples `(a; x₁, x₂, x₃; l₁, l₂, l₃; d)`. -/
structure Z8 (α : Type) where
  a : α
  x1 : α
  x2 : α
  x3 : α
  l1 : α
  l2 : α
  l3 : α
  d : α

/-- 3×3 matrices (row-major), used for transverse operators. -/
structure M3 (α : Type) where
  m11 : α
  m12 : α
  m13 : α
  m21 : α
  m22 : α
  m23 : α
  m31 : α
  m32 : α
  m33 : α

section Generic

variable {α : Type} [Add α] [Mul α] [Neg α]

/-- `p · q` in coordinates. -/
def dot3 (p1 p2 p3 q1 q2 q3 : α) : α := p1 * q1 + p2 * q2 + p3 * q3

/-- One component of the cross product: `p₂ q₃ − p₃ q₂`. -/
def crs (p2 p3 q2 q3 : α) : α := p2 * q3 + -(p3 * q2)

/-- The scaled Zorn product: the `T × T → T*` cross product is scaled by `lam`, the
`T* × T* → T` cross product by `mu`. -/
def zmulS (lam mu : α) (z w : Z8 α) : Z8 α :=
  ⟨z.a * w.a + dot3 w.l1 w.l2 w.l3 z.x1 z.x2 z.x3,
   z.a * w.x1 + w.d * z.x1 + -(mu * crs z.l2 z.l3 w.l2 w.l3),
   z.a * w.x2 + w.d * z.x2 + -(mu * crs z.l3 z.l1 w.l3 w.l1),
   z.a * w.x3 + w.d * z.x3 + -(mu * crs z.l1 z.l2 w.l1 w.l2),
   w.a * z.l1 + z.d * w.l1 + lam * crs z.x2 z.x3 w.x2 w.x3,
   w.a * z.l2 + z.d * w.l2 + lam * crs z.x3 z.x1 w.x3 w.x1,
   w.a * z.l3 + z.d * w.l3 + lam * crs z.x1 z.x2 w.x1 w.x2,
   z.d * w.d + dot3 z.l1 z.l2 z.l3 w.x1 w.x2 w.x3⟩

/-- **Zorn's vector-matrix product** (the oriented product, unit normalisation). -/
def zmulG (z w : Z8 α) : Z8 α :=
  ⟨z.a * w.a + dot3 w.l1 w.l2 w.l3 z.x1 z.x2 z.x3,
   z.a * w.x1 + w.d * z.x1 + -crs z.l2 z.l3 w.l2 w.l3,
   z.a * w.x2 + w.d * z.x2 + -crs z.l3 z.l1 w.l3 w.l1,
   z.a * w.x3 + w.d * z.x3 + -crs z.l1 z.l2 w.l1 w.l2,
   w.a * z.l1 + z.d * w.l1 + crs z.x2 z.x3 w.x2 w.x3,
   w.a * z.l2 + z.d * w.l2 + crs z.x3 z.x1 w.x3 w.x1,
   w.a * z.l3 + z.d * w.l3 + crs z.x1 z.x2 w.x1 w.x2,
   z.d * w.d + dot3 z.l1 z.l2 z.l3 w.x1 w.x2 w.x3⟩

/-- The quadratic norm `N(a, x, α, d) = a d − α(x)`. -/
def normG (z : Z8 α) : α := z.a * z.d + -dot3 z.l1 z.l2 z.l3 z.x1 z.x2 z.x3

/-- Its polarisation `B(z, w) = a e + c d − α(y) − β(x)` (`= N(z+w) − N(z) − N(w)`). -/
def polG (z w : Z8 α) : α :=
  z.a * w.d + w.a * z.d + -dot3 z.l1 z.l2 z.l3 w.x1 w.x2 w.x3 + -dot3 w.l1 w.l2 w.l3 z.x1 z.x2 z.x3

/-- Conjugation `(a, x, α, d) ↦ (d, −x, −α, a)`. -/
def conjG (z : Z8 α) : Z8 α := ⟨z.d, -z.x1, -z.x2, -z.x3, -z.l1, -z.l2, -z.l3, z.a⟩

/-- The orientation-reversing linear map `θ = (a, −x, −α, d)`. -/
def thetaG (z : Z8 α) : Z8 α := ⟨z.a, -z.x1, -z.x2, -z.x3, -z.l1, -z.l2, -z.l3, z.d⟩

def addG (z w : Z8 α) : Z8 α :=
  ⟨z.a + w.a, z.x1 + w.x1, z.x2 + w.x2, z.x3 + w.x3, z.l1 + w.l1, z.l2 + w.l2, z.l3 + w.l3, z.d + w.d⟩

def negG (z : Z8 α) : Z8 α := ⟨-z.a, -z.x1, -z.x2, -z.x3, -z.l1, -z.l2, -z.l3, -z.d⟩

def smulG (c : α) (z : Z8 α) : Z8 α :=
  ⟨c * z.a, c * z.x1, c * z.x2, c * z.x3, c * z.l1, c * z.l2, c * z.l3, c * z.d⟩

/-- The associator `(xy)z − x(yz)`. -/
def assocG (x y z : Z8 α) : Z8 α := addG (zmulG (zmulG x y) z) (negG (zmulG x (zmulG y z)))

/-- Bilinear defect term `Φ(z, w) = α(x)β(y) − α(y)β(x)` of the scaled family. -/
def phiG (z w : Z8 α) : α :=
  dot3 z.l1 z.l2 z.l3 z.x1 z.x2 z.x3 * dot3 w.l1 w.l2 w.l3 w.x1 w.x2 w.x3 +
  -(dot3 z.l1 z.l2 z.l3 w.x1 w.x2 w.x3 * dot3 w.l1 w.l2 w.l3 z.x1 z.x2 z.x3)

/-- The determinant / volume `vol(p, q, r) = p · (q × r)` in coordinates. -/
def det3 (p1 p2 p3 q1 q2 q3 r1 r2 r3 : α) : α :=
  p1 * crs q2 q3 r2 r3 + p2 * crs q3 q1 r3 r1 + p3 * crs q1 q2 r1 r2

/-- Matrix action on a coordinate vector: `(M p)ᵢ = Σⱼ mᵢⱼ pⱼ`. -/
def mv1 (M : M3 α) (p1 p2 p3 : α) : α := M.m11 * p1 + M.m12 * p2 + M.m13 * p3
def mv2 (M : M3 α) (p1 p2 p3 : α) : α := M.m21 * p1 + M.m22 * p2 + M.m23 * p3
def mv3 (M : M3 α) (p1 p2 p3 : α) : α := M.m31 * p1 + M.m32 * p2 + M.m33 * p3

/-- Contragredient action on covector coordinates: `(l ∘ M)ⱼ = Σᵢ lᵢ mᵢⱼ`. -/
def vm1 (M : M3 α) (l1 l2 l3 : α) : α := l1 * M.m11 + l2 * M.m21 + l3 * M.m31
def vm2 (M : M3 α) (l1 l2 l3 : α) : α := l1 * M.m12 + l2 * M.m22 + l3 * M.m32
def vm3 (M : M3 α) (l1 l2 l3 : α) : α := l1 * M.m13 + l2 * M.m23 + l3 * M.m33

/-- The candidate action `D_M(a, x, α, d) = (0, M x, −α ∘ M, 0)` (`zr` is the zero). -/
def derivG (zr : α) (M : M3 α) (z : Z8 α) : Z8 α :=
  ⟨zr, mv1 M z.x1 z.x2 z.x3, mv2 M z.x1 z.x2 z.x3, mv3 M z.x1 z.x2 z.x3,
   -vm1 M z.l1 z.l2 z.l3, -vm2 M z.l1 z.l2 z.l3, -vm3 M z.l1 z.l2 z.l3, zr⟩

/-- The trace. -/
def tr3 (M : M3 α) : α := M.m11 + M.m22 + M.m33


/-- Linear combination `Σ cₖ Bₖ` of a tuple of tuples. -/
def lin8G (c : Z8 α) (B : Z8 (Z8 α)) : Z8 α :=
  addG (addG (addG (addG (addG (addG (addG (smulG c.a B.a) (smulG c.x1 B.x1)) (smulG c.x2 B.x2))
    (smulG c.x3 B.x3)) (smulG c.l1 B.l1)) (smulG c.l2 B.l2)) (smulG c.l3 B.l3)) (smulG c.d B.d)

end Generic

/-! ## Symbolic variables -/

/-- Successor of a variable index. -/
def vs (k : TreeN) : TreeN := UnitChild.only :: k

/-- A symbolic coordinate tuple with variables `k, k+1, …, k+7`. -/
def symZ (k : TreeN) : Z8 PE :=
  ⟨PE.var k, PE.var (vs k), PE.var (vs (vs k)), PE.var (vs (vs (vs k))),
   PE.var (vs (vs (vs (vs k)))), PE.var (vs (vs (vs (vs (vs k))))),
   PE.var (vs (vs (vs (vs (vs (vs k)))))), PE.var (vs (vs (vs (vs (vs (vs (vs k)))))))⟩

def k8 : TreeN := vs (vs (vs (vs (vs (vs (vs (vs [])))))))
def k16 : TreeN := k8 + k8
def k24 : TreeN := k16 + k8

def sZ : Z8 PE := symZ []
def sW : Z8 PE := symZ k8
def sU : Z8 PE := symZ k16

/-- A symbolic matrix with variables `k, …, k+8`. -/
def symM (k : TreeN) : M3 PE :=
  ⟨PE.var k, PE.var (vs k), PE.var (vs (vs k)), PE.var (vs (vs (vs k))),
   PE.var (vs (vs (vs (vs k)))), PE.var (vs (vs (vs (vs (vs k))))),
   PE.var (vs (vs (vs (vs (vs (vs k)))))), PE.var (vs (vs (vs (vs (vs (vs (vs k))))))),
   PE.var (vs (vs (vs (vs (vs (vs (vs (vs k))))))))⟩

/-- A symbolic trace-zero matrix (`m₃₃ := −(m₁₁ + m₂₂)`). -/
def symM0 (k : TreeN) : M3 PE :=
  let M := symM k
  ⟨M.m11, M.m12, M.m13, M.m21, M.m22, M.m23, M.m31, M.m32, -(M.m11 + M.m22)⟩

def toL {K : Type} (z : Z8 K) : List K := [z.a, z.x1, z.x2, z.x3, z.l1, z.l2, z.l3, z.d]

def mToL {K : Type} (M : M3 K) : List K :=
  [M.m11, M.m12, M.m13, M.m21, M.m22, M.m23, M.m31, M.m32, M.m33]

def oneP : Z8 PE := ⟨PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩

/-! ## Certificates (kernel-evaluated) -/

theorem c_norm : polyCheck (normG (zmulG sZ sW)) (normG sZ * normG sW) = true := by decide +kernel

theorem c_normS : polyCheck (normG (zmulS (PE.var k16) (PE.var (vs k16)) sZ sW))
    (normG sZ * normG sW + (PE.var k16 * PE.var (vs k16) + -PE.one) * phiG sZ sW) = true := by
  decide +kernel

theorem c_pol : polyCheck (normG (addG sZ sW)) (normG sZ + normG sW + polG sZ sW) = true := by
  decide +kernel

theorem c_normsmul : polyCheck (normG (smulG (PE.var k16) sZ))
    (PE.var k16 * PE.var k16 * normG sZ) = true := by decide +kernel

theorem c_normconj : polyCheck (normG (conjG sZ)) (normG sZ) = true := by decide +kernel

section CertZ8
/-- A componentwise certificate for an identity between two tuples. -/
def checkZ (z w : Z8 PE) : Bool :=
  polyCheck z.a w.a && polyCheck z.x1 w.x1 && polyCheck z.x2 w.x2 && polyCheck z.x3 w.x3 &&
  polyCheck z.l1 w.l1 && polyCheck z.l2 w.l2 && polyCheck z.l3 w.l3 && polyCheck z.d w.d
end CertZ8

theorem c_unitL : checkZ (zmulG oneP sZ) sZ = true := by decide +kernel
theorem c_unitR : checkZ (zmulG sZ oneP) sZ = true := by decide +kernel
theorem c_zconj : checkZ (zmulG sZ (conjG sZ)) (smulG (normG sZ) oneP) = true := by decide +kernel
theorem c_conjz : checkZ (zmulG (conjG sZ) sZ) (smulG (normG sZ) oneP) = true := by decide +kernel
theorem c_conjanti : checkZ (conjG (zmulG sZ sW)) (zmulG (conjG sW) (conjG sZ)) = true := by
  decide +kernel
theorem c_conjconj : checkZ (conjG (conjG sZ)) sZ = true := by decide +kernel
theorem c_altL : checkZ (zmulG sZ (zmulG sZ sW)) (zmulG (zmulG sZ sZ) sW) = true := by decide +kernel
theorem c_altR : checkZ (zmulG (zmulG sW sZ) sZ) (zmulG sW (zmulG sZ sZ)) = true := by decide +kernel
theorem c_flex : checkZ (zmulG (zmulG sZ sW) sZ) (zmulG sZ (zmulG sW sZ)) = true := by decide +kernel
theorem c_theta : checkZ (thetaG (zmulS (-PE.one) (-PE.one) sZ sW)) (zmulG (thetaG sZ) (thetaG sW))
    = true := by decide +kernel
theorem c_S11 : checkZ (zmulS PE.one PE.one sZ sW) (zmulG sZ sW) = true := by decide +kernel
/-- Quadratic relation `z² − B(z,1) z + N(z) 1 = 0` (`B(z,1) = a + d`, the trace). -/
theorem c_quad : checkZ (addG (zmulG sZ sZ) (smulG (normG sZ) oneP))
    (smulG (polG sZ oneP) sZ) = true := by decide +kernel
theorem c_derivT : checkZ (derivG PE.zero (symM0 k16) (zmulG sZ sW))
    (addG (zmulG (derivG PE.zero (symM0 k16) sZ) sW) (zmulG sZ (derivG PE.zero (symM0 k16) sW)))
    = true := by decide +kernel


/-! ## Certificates for the three-dimensional formulas (volume, cross products, pairing) -/

/-- Variable number `n` (`v n = PE.var (n-th index)`), via a list of indices. -/
def vv : TreeN → PE := PE.var
def i0 : TreeN := []
def i1 : TreeN := vs i0
def i2 : TreeN := vs i1
def i3 : TreeN := vs i2
def i4 : TreeN := vs i3
def i5 : TreeN := vs i4
def i6 : TreeN := vs i5
def i7 : TreeN := vs i6
def i8 : TreeN := vs i7
def i9 : TreeN := vs i8
def i10 : TreeN := vs i9
def i11 : TreeN := vs i10
def i12 : TreeN := vs i11

theorem c_dot_add : polyCheck (dot3 (vv i0) (vv i1) (vv i2) (vv i3 + vv i6) (vv i4 + vv i7) (vv i5 + vv i8))
    (dot3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) + dot3 (vv i0) (vv i1) (vv i2) (vv i6) (vv i7) (vv i8))
    = true := by decide +kernel
theorem c_dot_smul : polyCheck (dot3 (vv i0) (vv i1) (vv i2) (vv i12 * vv i3) (vv i12 * vv i4) (vv i12 * vv i5))
    (vv i12 * dot3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5)) = true := by decide +kernel
theorem c_dot_comm : polyCheck (dot3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5))
    (dot3 (vv i3) (vv i4) (vv i5) (vv i0) (vv i1) (vv i2)) = true := by decide +kernel
theorem c_det_add3 : polyCheck (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5)
      (vv i6 + vv i9) (vv i7 + vv i10) (vv i8 + vv i11))
    (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8) +
     det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i9) (vv i10) (vv i11)) = true := by
  decide +kernel
theorem c_det_smul3 : polyCheck (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5)
      (vv i12 * vv i6) (vv i12 * vv i7) (vv i12 * vv i8))
    (vv i12 * det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8)) = true := by
  decide +kernel
theorem c_det_cyc : polyCheck (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8))
    (det3 (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8) (vv i0) (vv i1) (vv i2)) = true := by
  decide +kernel
theorem c_det_swap12 : polyCheck (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8))
    (-det3 (vv i3) (vv i4) (vv i5) (vv i0) (vv i1) (vv i2) (vv i6) (vv i7) (vv i8)) = true := by
  decide +kernel
theorem c_det_rep : polyCheck (det3 (vv i0) (vv i1) (vv i2) (vv i0) (vv i1) (vv i2) (vv i6) (vv i7) (vv i8))
    PE.zero = true := by decide +kernel
theorem c_det_e1 : polyCheck (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) PE.one PE.zero PE.zero)
    (crs (vv i1) (vv i2) (vv i4) (vv i5)) = true := by decide +kernel
theorem c_det_e2 : polyCheck (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) PE.zero PE.one PE.zero)
    (crs (vv i2) (vv i0) (vv i5) (vv i3)) = true := by decide +kernel
theorem c_det_e3 : polyCheck (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) PE.zero PE.zero PE.one)
    (crs (vv i0) (vv i1) (vv i3) (vv i4)) = true := by decide +kernel
theorem c_det_cross : polyCheck (dot3 (vv i6) (vv i7) (vv i8) (crs (vv i1) (vv i2) (vv i4) (vv i5))
      (crs (vv i2) (vv i0) (vv i5) (vv i3)) (crs (vv i0) (vv i1) (vv i3) (vv i4)))
    (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8)) = true := by
  decide +kernel
theorem c_crs_anti : polyCheck (crs (vv i0) (vv i1) (vv i2) (vv i3)) (-crs (vv i2) (vv i3) (vv i0) (vv i1))
    = true := by decide +kernel
theorem c_crs_self : polyCheck (crs (vv i0) (vv i1) (vv i0) (vv i1)) PE.zero = true := by decide +kernel
theorem c_det_id : polyCheck (det3 PE.one PE.zero PE.zero PE.zero PE.one PE.zero PE.zero PE.zero PE.one)
    PE.one = true := by decide +kernel
theorem c_dot_e1 : polyCheck (dot3 (vv i0) (vv i1) (vv i2) PE.one PE.zero PE.zero) (vv i0) = true := by
  decide +kernel
theorem c_dot_e2 : polyCheck (dot3 (vv i0) (vv i1) (vv i2) PE.zero PE.one PE.zero) (vv i1) = true := by
  decide +kernel
theorem c_dot_e3 : polyCheck (dot3 (vv i0) (vv i1) (vv i2) PE.zero PE.zero PE.one) (vv i2) = true := by
  decide +kernel
/-- Binet–Cauchy: `(x × y)·(α × β) = (α·x)(β·y) − (α·y)(β·x)`. -/
theorem c_binet : polyCheck (dot3 (crs (vv i1) (vv i2) (vv i4) (vv i5)) (crs (vv i2) (vv i0) (vv i5) (vv i3))
      (crs (vv i0) (vv i1) (vv i3) (vv i4)) (crs (vv i7) (vv i8) (vv i10) (vv i11))
      (crs (vv i8) (vv i6) (vv i11) (vv i9)) (crs (vv i6) (vv i7) (vv i9) (vv i10)))
    (dot3 (vv i6) (vv i7) (vv i8) (vv i0) (vv i1) (vv i2) * dot3 (vv i9) (vv i10) (vv i11) (vv i3) (vv i4) (vv i5) +
     -(dot3 (vv i6) (vv i7) (vv i8) (vv i3) (vv i4) (vv i5) * dot3 (vv i9) (vv i10) (vv i11) (vv i0) (vv i1) (vv i2)))
    = true := by decide +kernel

def eP : Z8 (Z8 PE) :=
  ⟨⟨PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩, ⟨PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩, ⟨PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩, ⟨PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero⟩, ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero⟩, ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero⟩, ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero⟩, ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩⟩

theorem c_lin8 : checkZ (lin8G sZ eP) sZ = true := by decide +kernel


/-! ### Change of basis, Cramer's rule and the pairing determinant -/

/-- `(Σᵢ aᵢ gᵢ)_k` for a coordinate frame `g`. -/
def lc3 {α : Type} [Add α] [Mul α] (a1 a2 a3 g1 g2 g3 : α) : α := a1 * g1 + a2 * g2 + a3 * g3

def i13 : TreeN := vs i12
def i14 : TreeN := vs i13
def i15 : TreeN := vs i14
def i16 : TreeN := vs i15
def i17 : TreeN := vs i16
theorem c_det_mul : polyCheck (det3 (lc3 (vv i0) (vv i1) (vv i2) (vv i9) (vv i12) (vv i15)) (lc3 (vv i0) (vv i1) (vv i2) (vv i10) (vv i13) (vv i16)) (lc3 (vv i0) (vv i1) (vv i2) (vv i11) (vv i14) (vv i17)) (lc3 (vv i3) (vv i4) (vv i5) (vv i9) (vv i12) (vv i15)) (lc3 (vv i3) (vv i4) (vv i5) (vv i10) (vv i13) (vv i16)) (lc3 (vv i3) (vv i4) (vv i5) (vv i11) (vv i14) (vv i17)) (lc3 (vv i6) (vv i7) (vv i8) (vv i9) (vv i12) (vv i15)) (lc3 (vv i6) (vv i7) (vv i8) (vv i10) (vv i13) (vv i16)) (lc3 (vv i6) (vv i7) (vv i8) (vv i11) (vv i14) (vv i17)))
    (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8) * det3 (vv i9) (vv i10) (vv i11) (vv i12) (vv i13) (vv i14) (vv i15) (vv i16) (vv i17)) = true := by
  decide +kernel
theorem c_cramer1 : polyCheck (det3 (vv i9) (vv i10) (vv i11) (vv i12) (vv i13) (vv i14) (vv i15) (vv i16) (vv i17) * (vv i0))
    (det3 (vv i0) (vv i1) (vv i2) (vv i12) (vv i13) (vv i14) (vv i15) (vv i16) (vv i17) * (vv i9) + det3 (vv i9) (vv i10) (vv i11) (vv i0) (vv i1) (vv i2) (vv i15) (vv i16) (vv i17) * (vv i12) +
     det3 (vv i9) (vv i10) (vv i11) (vv i12) (vv i13) (vv i14) (vv i0) (vv i1) (vv i2) * (vv i15)) = true := by decide +kernel
theorem c_cramer2 : polyCheck (det3 (vv i9) (vv i10) (vv i11) (vv i12) (vv i13) (vv i14) (vv i15) (vv i16) (vv i17) * (vv i1))
    (det3 (vv i0) (vv i1) (vv i2) (vv i12) (vv i13) (vv i14) (vv i15) (vv i16) (vv i17) * (vv i10) + det3 (vv i9) (vv i10) (vv i11) (vv i0) (vv i1) (vv i2) (vv i15) (vv i16) (vv i17) * (vv i13) +
     det3 (vv i9) (vv i10) (vv i11) (vv i12) (vv i13) (vv i14) (vv i0) (vv i1) (vv i2) * (vv i16)) = true := by decide +kernel
theorem c_cramer3 : polyCheck (det3 (vv i9) (vv i10) (vv i11) (vv i12) (vv i13) (vv i14) (vv i15) (vv i16) (vv i17) * (vv i2))
    (det3 (vv i0) (vv i1) (vv i2) (vv i12) (vv i13) (vv i14) (vv i15) (vv i16) (vv i17) * (vv i11) + det3 (vv i9) (vv i10) (vv i11) (vv i0) (vv i1) (vv i2) (vv i15) (vv i16) (vv i17) * (vv i14) +
     det3 (vv i9) (vv i10) (vv i11) (vv i12) (vv i13) (vv i14) (vv i0) (vv i1) (vv i2) * (vv i17)) = true := by decide +kernel
theorem c_pairdet : polyCheck (det3 (dot3 (vv i0) (vv i1) (vv i2) (vv i9) (vv i10) (vv i11)) (dot3 (vv i0) (vv i1) (vv i2) (vv i12) (vv i13) (vv i14)) (dot3 (vv i0) (vv i1) (vv i2) (vv i15) (vv i16) (vv i17)) (dot3 (vv i3) (vv i4) (vv i5) (vv i9) (vv i10) (vv i11)) (dot3 (vv i3) (vv i4) (vv i5) (vv i12) (vv i13) (vv i14)) (dot3 (vv i3) (vv i4) (vv i5) (vv i15) (vv i16) (vv i17)) (dot3 (vv i6) (vv i7) (vv i8) (vv i9) (vv i10) (vv i11)) (dot3 (vv i6) (vv i7) (vv i8) (vv i12) (vv i13) (vv i14)) (dot3 (vv i6) (vv i7) (vv i8) (vv i15) (vv i16) (vv i17)))
    (det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8) * det3 (vv i9) (vv i10) (vv i11) (vv i12) (vv i13) (vv i14) (vv i15) (vv i16) (vv i17)) = true := by
  decide +kernel

/-! ### Polarisation against the coordinate basis -/

theorem c_pol_a : polyCheck (polG sZ ⟨PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩) (sZ.d) = true := by decide +kernel
theorem c_pol_x1 : polyCheck (polG sZ ⟨PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩) (-sZ.l1) = true := by decide +kernel
theorem c_pol_x2 : polyCheck (polG sZ ⟨PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩) (-sZ.l2) = true := by decide +kernel
theorem c_pol_x3 : polyCheck (polG sZ ⟨PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero⟩) (-sZ.l3) = true := by decide +kernel
theorem c_pol_l1 : polyCheck (polG sZ ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero⟩) (-sZ.x1) = true := by decide +kernel
theorem c_pol_l2 : polyCheck (polG sZ ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero⟩) (-sZ.x2) = true := by decide +kernel
theorem c_pol_l3 : polyCheck (polG sZ ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero⟩) (-sZ.x3) = true := by decide +kernel
theorem c_pol_d : polyCheck (polG sZ ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩) (sZ.a) = true := by decide +kernel

/-! ## Transfer to an arbitrary commutative ring -/

section Transfer

variable {K : Type} [CRing K]

omit [CRing K] in
theorem z8_ext {z w : Z8 K} (ha : z.a = w.a) (h1 : z.x1 = w.x1) (h2 : z.x2 = w.x2)
    (h3 : z.x3 = w.x3) (h4 : z.l1 = w.l1) (h5 : z.l2 = w.l2) (h6 : z.l3 = w.l3) (hd : z.d = w.d) :
    z = w := by
  cases z
  cases w
  cases ha; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases hd
  rfl

/-- Unpack a componentwise certificate. -/
theorem checkZ_sound (ρ : TreeN → K) {z w : Z8 PE} (h : checkZ z w = true) :
    z.a.eval ρ = w.a.eval ρ ∧ z.x1.eval ρ = w.x1.eval ρ ∧ z.x2.eval ρ = w.x2.eval ρ ∧
    z.x3.eval ρ = w.x3.eval ρ ∧ z.l1.eval ρ = w.l1.eval ρ ∧ z.l2.eval ρ = w.l2.eval ρ ∧
    z.l3.eval ρ = w.l3.eval ρ ∧ z.d.eval ρ = w.d.eval ρ := by
  unfold checkZ at h
  have e := Bool.and_eq_true_iff.mp h
  have e1 := Bool.and_eq_true_iff.mp e.1
  have e2 := Bool.and_eq_true_iff.mp e1.1
  have e3 := Bool.and_eq_true_iff.mp e2.1
  have e4 := Bool.and_eq_true_iff.mp e3.1
  have e5 := Bool.and_eq_true_iff.mp e4.1
  have e6 := Bool.and_eq_true_iff.mp e5.1
  exact ⟨polyCheck_sound ρ e6.1, polyCheck_sound ρ e6.2, polyCheck_sound ρ e5.2,
    polyCheck_sound ρ e4.2, polyCheck_sound ρ e3.2, polyCheck_sound ρ e2.2, polyCheck_sound ρ e1.2,
    polyCheck_sound ρ e.2⟩

/-- The evaluation of a symbolic tuple, componentwise. -/
def evZ (ρ : TreeN → K) (z : Z8 PE) : Z8 K :=
  ⟨z.a.eval ρ, z.x1.eval ρ, z.x2.eval ρ, z.x3.eval ρ, z.l1.eval ρ, z.l2.eval ρ, z.l3.eval ρ,
   z.d.eval ρ⟩

theorem eqZ_of_check (ρ : TreeN → K) {z w : Z8 PE} (h : checkZ z w = true) : evZ ρ z = evZ ρ w := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := checkZ_sound ρ h
  exact z8_ext h1 h2 h3 h4 h5 h6 h7 h8

/-- The unit `1 = (1, 0, 0, 1)`. -/
def oneK : Z8 K := ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙⟩

theorem evZ_sZ (z w u : Z8 K) (l : List K) : evZ (lookup (toL z ++ (toL w ++ (toL u ++ l)))) sZ = z := rfl
theorem evZ_sW (z w u : Z8 K) (l : List K) : evZ (lookup (toL z ++ (toL w ++ (toL u ++ l)))) sW = w := rfl

/-- **Norm composition** `N(zw) = N(z) N(w)`. -/
theorem normG_mul (z w : Z8 K) : normG (zmulG z w) = normG z * normG w :=
  polyCheck_sound (lookup (toL z ++ toL w)) c_norm

/-- **Normalisation defect of the scaled family**:
`N(z ·_{λ,μ} w) = N(z) N(w) + (λμ − 1) Φ(z, w)`. -/
theorem normS_defect (lam mu : K) (z w : Z8 K) :
    normG (zmulS lam mu z w) = normG z * normG w + (lam * mu + -𝟙) * phiG z w :=
  polyCheck_sound (lookup (toL z ++ (toL w ++ [lam, mu]))) c_normS

/-- Polarisation: `N(z + w) = N(z) + N(w) + B(z, w)`. -/
theorem normG_add (z w : Z8 K) : normG (addG z w) = normG z + normG w + polG z w :=
  polyCheck_sound (lookup (toL z ++ toL w)) c_pol

/-- Homogeneity of degree two. -/
theorem normG_smul (c : K) (z : Z8 K) : normG (smulG c z) = c * c * normG z :=
  polyCheck_sound (lookup (toL z ++ (toL z ++ [c]))) c_normsmul

theorem normG_conj (z : Z8 K) : normG (conjG z) = normG z :=
  polyCheck_sound (lookup (toL z)) c_normconj

theorem zmulG_one_left (z : Z8 K) : zmulG oneK z = z :=
  eqZ_of_check (lookup (toL z)) c_unitL

theorem zmulG_one_right (z : Z8 K) : zmulG z oneK = z :=
  eqZ_of_check (lookup (toL z)) c_unitR

/-- `z · z̄ = N(z) 1`. -/
theorem zmulG_conj (z : Z8 K) : zmulG z (conjG z) = smulG (normG z) oneK :=
  eqZ_of_check (lookup (toL z)) c_zconj

/-- `z̄ · z = N(z) 1`. -/
theorem conjG_zmulG (z : Z8 K) : zmulG (conjG z) z = smulG (normG z) oneK :=
  eqZ_of_check (lookup (toL z)) c_conjz

/-- Conjugation reverses products: `conj(z w) = conj(w) conj(z)`. -/
theorem conjG_anti (z w : Z8 K) : conjG (zmulG z w) = zmulG (conjG w) (conjG z) :=
  eqZ_of_check (lookup (toL z ++ toL w)) c_conjanti

theorem conjG_conjG (z : Z8 K) : conjG (conjG z) = z :=
  eqZ_of_check (lookup (toL z)) c_conjconj

/-- **Left alternativity** `z(zw) = (zz)w`. -/
theorem alt_left (z w : Z8 K) : zmulG z (zmulG z w) = zmulG (zmulG z z) w :=
  eqZ_of_check (lookup (toL z ++ toL w)) c_altL

/-- **Right alternativity** `(wz)z = w(zz)`. -/
theorem alt_right (z w : Z8 K) : zmulG (zmulG w z) z = zmulG w (zmulG z z) :=
  eqZ_of_check (lookup (toL z ++ toL w)) c_altR

/-- **Flexibility** `(zw)z = z(wz)`. -/
theorem flexible (z w : Z8 K) : zmulG (zmulG z w) z = zmulG z (zmulG w z) :=
  eqZ_of_check (lookup (toL z ++ toL w)) c_flex

/-- The opposite orientation (both cross products negated) gives an isomorphic algebra via
`θ`: `θ(z ·₋ w) = θ(z) θ(w)`. -/
theorem thetaG_mul (z w : Z8 K) :
    thetaG (zmulS (-𝟙) (-𝟙) z w) = zmulG (thetaG z) (thetaG w) :=
  eqZ_of_check (lookup (toL z ++ toL w)) c_theta

theorem zmulS_one (z w : Z8 K) : zmulS 𝟙 𝟙 z w = zmulG z w :=
  eqZ_of_check (lookup (toL z ++ toL w)) c_S11

/-- Quadratic (degree-two) relation `z² + N(z) 1 = B(z, 1) z`. -/
theorem quadratic_relation (z : Z8 K) :
    addG (zmulG z z) (smulG (normG z) oneK) = smulG (polG z oneK) z :=
  eqZ_of_check (lookup (toL z)) c_quad

/-- Matrices with `m₃₃ = −(m₁₁ + m₂₂)` written explicitly. -/
def traceless (M : M3 K) : M3 K := ⟨M.m11, M.m12, M.m13, M.m21, M.m22, M.m23, M.m31, M.m32, -(M.m11 + M.m22)⟩

theorem traceless_eq {M : M3 K} (h : tr3 M = 𝟘) : traceless M = M := by
  cases M with
  | mk m11 m12 m13 m21 m22 m23 m31 m32 m33 =>
    have h' : m11 + m22 + m33 = 𝟘 := h
    have e : m33 = -(m11 + m22) := by
      rw [add_comm] at h'
      exact add_eq_zero_iff_eq_neg h'
    show (⟨m11, m12, m13, m21, m22, m23, m31, m32, -(m11 + m22)⟩ : M3 K) = _
    rw [e]

/-- **Trace-zero transverse matrices act by derivations**:
`D_M(zw) = D_M(z) w + z D_M(w)` whenever `tr M = 0`. -/
theorem derivG_of_trace_zero (M : M3 K) (h : tr3 M = 𝟘) (z w : Z8 K) :
    derivG 𝟘 M (zmulG z w) = addG (zmulG (derivG 𝟘 M z) w) (zmulG z (derivG 𝟘 M w)) := by
  rw [← traceless_eq h]
  exact eqZ_of_check (lookup (toL z ++ (toL w ++ mToL M))) c_derivT


/-! ### Three-dimensional formulas over `K` -/

section Formulas
def env13 (p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 c : K) : TreeN → K :=
  lookup [p1, p2, p3, q1, q2, q3, r1, r2, r3, s1, s2, s3, c]

variable (p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 c : K)

theorem dot3_add : dot3 p1 p2 p3 (q1 + r1) (q2 + r2) (q3 + r3) =
    dot3 p1 p2 p3 q1 q2 q3 + dot3 p1 p2 p3 r1 r2 r3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 r1 r2 r3 𝟘 𝟘 𝟘 𝟘) c_dot_add
theorem dot3_smul : dot3 p1 p2 p3 (c * q1) (c * q2) (c * q3) = c * dot3 p1 p2 p3 q1 q2 q3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 c) c_dot_smul
theorem dot3_comm : dot3 p1 p2 p3 q1 q2 q3 = dot3 q1 q2 q3 p1 p2 p3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_dot_comm
theorem det3_add3 : det3 p1 p2 p3 q1 q2 q3 (r1 + s1) (r2 + s2) (r3 + s3) =
    det3 p1 p2 p3 q1 q2 q3 r1 r2 r3 + det3 p1 p2 p3 q1 q2 q3 s1 s2 s3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 𝟘) c_det_add3
theorem det3_smul3 : det3 p1 p2 p3 q1 q2 q3 (c * r1) (c * r2) (c * r3) =
    c * det3 p1 p2 p3 q1 q2 q3 r1 r2 r3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 r1 r2 r3 𝟘 𝟘 𝟘 c) c_det_smul3
theorem det3_cyc : det3 p1 p2 p3 q1 q2 q3 r1 r2 r3 = det3 q1 q2 q3 r1 r2 r3 p1 p2 p3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 r1 r2 r3 𝟘 𝟘 𝟘 𝟘) c_det_cyc
theorem det3_swap12 : det3 p1 p2 p3 q1 q2 q3 r1 r2 r3 = -det3 q1 q2 q3 p1 p2 p3 r1 r2 r3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 r1 r2 r3 𝟘 𝟘 𝟘 𝟘) c_det_swap12
theorem det3_rep : det3 p1 p2 p3 p1 p2 p3 r1 r2 r3 = 𝟘 :=
  polyCheck_sound (env13 p1 p2 p3 𝟘 𝟘 𝟘 r1 r2 r3 𝟘 𝟘 𝟘 𝟘) c_det_rep
theorem det3_e1 : det3 p1 p2 p3 q1 q2 q3 𝟙 𝟘 𝟘 = crs p2 p3 q2 q3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_det_e1
theorem det3_e2 : det3 p1 p2 p3 q1 q2 q3 𝟘 𝟙 𝟘 = crs p3 p1 q3 q1 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_det_e2
theorem det3_e3 : det3 p1 p2 p3 q1 q2 q3 𝟘 𝟘 𝟙 = crs p1 p2 q1 q2 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_det_e3
theorem dot3_cross : dot3 r1 r2 r3 (crs p2 p3 q2 q3) (crs p3 p1 q3 q1) (crs p1 p2 q1 q2) =
    det3 p1 p2 p3 q1 q2 q3 r1 r2 r3 :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 r1 r2 r3 𝟘 𝟘 𝟘 𝟘) c_det_cross
theorem crs_anti : crs p1 p2 q1 q2 = -crs q1 q2 p1 p2 :=
  polyCheck_sound (env13 p1 p2 q1 q2 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_crs_anti
theorem crs_self : crs p1 p2 p1 p2 = 𝟘 :=
  polyCheck_sound (env13 p1 p2 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_crs_self
theorem det3_id : det3 (𝟙 : K) 𝟘 𝟘 𝟘 𝟙 𝟘 𝟘 𝟘 𝟙 = 𝟙 :=
  polyCheck_sound (env13 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_det_id
theorem dot3_e1 : dot3 p1 p2 p3 𝟙 𝟘 𝟘 = p1 :=
  polyCheck_sound (env13 p1 p2 p3 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_dot_e1
theorem dot3_e2 : dot3 p1 p2 p3 𝟘 𝟙 𝟘 = p2 :=
  polyCheck_sound (env13 p1 p2 p3 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_dot_e2
theorem dot3_e3 : dot3 p1 p2 p3 𝟘 𝟘 𝟙 = p3 :=
  polyCheck_sound (env13 p1 p2 p3 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_dot_e3
/-- Binet–Cauchy identity in coordinates. -/
theorem binet3 : dot3 (crs p2 p3 q2 q3) (crs p3 p1 q3 q1) (crs p1 p2 q1 q2)
      (crs r2 r3 s2 s3) (crs r3 r1 s3 s1) (crs r1 r2 s1 s2) =
    dot3 r1 r2 r3 p1 p2 p3 * dot3 s1 s2 s3 q1 q2 q3 + -(dot3 r1 r2 r3 q1 q2 q3 * dot3 s1 s2 s3 p1 p2 p3) :=
  polyCheck_sound (env13 p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3 𝟘) c_binet

end Formulas

/-- The coordinate unit tuples. -/
def eK : Z8 (Z8 K) :=
  ⟨⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩, ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩, ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩, ⟨𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩, ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘⟩, ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘⟩, ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘⟩, ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙⟩⟩

theorem lin8G_eK (c : Z8 K) : lin8G c eK = c :=
  eqZ_of_check (lookup (toL c)) c_lin8

section Frames
variable (a1 a2 a3 b1 b2 b3 c1 c2 c3 g11 g12 g13 g21 g22 g23 g31 g32 g33 : K)

/-- **Change of basis**: `vol(Σ aᵢgᵢ, Σ bᵢgᵢ, Σ cᵢgᵢ) = det(a, b, c) · vol(g₁, g₂, g₃)`. -/
theorem det3_mul : det3 (lc3 a1 a2 a3 g11 g21 g31) (lc3 a1 a2 a3 g12 g22 g32) (lc3 a1 a2 a3 g13 g23 g33) (lc3 b1 b2 b3 g11 g21 g31) (lc3 b1 b2 b3 g12 g22 g32) (lc3 b1 b2 b3 g13 g23 g33) (lc3 c1 c2 c3 g11 g21 g31) (lc3 c1 c2 c3 g12 g22 g32) (lc3 c1 c2 c3 g13 g23 g33) =
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 * det3 g11 g12 g13 g21 g22 g23 g31 g32 g33 :=
  polyCheck_sound (lookup [a1, a2, a3, b1, b2, b3, c1, c2, c3, g11, g12, g13, g21, g22, g23, g31, g32, g33]) c_det_mul

theorem cramer1 : det3 g11 g12 g13 g21 g22 g23 g31 g32 g33 * a1 =
    det3 a1 a2 a3 g21 g22 g23 g31 g32 g33 * g11 + det3 g11 g12 g13 a1 a2 a3 g31 g32 g33 * g21 +
    det3 g11 g12 g13 g21 g22 g23 a1 a2 a3 * g31 :=
  polyCheck_sound (lookup [a1, a2, a3, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, g11, g12, g13, g21, g22, g23, g31, g32, g33]) c_cramer1

theorem cramer2 : det3 g11 g12 g13 g21 g22 g23 g31 g32 g33 * a2 =
    det3 a1 a2 a3 g21 g22 g23 g31 g32 g33 * g12 + det3 g11 g12 g13 a1 a2 a3 g31 g32 g33 * g22 +
    det3 g11 g12 g13 g21 g22 g23 a1 a2 a3 * g32 :=
  polyCheck_sound (lookup [a1, a2, a3, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, g11, g12, g13, g21, g22, g23, g31, g32, g33]) c_cramer2

theorem cramer3 : det3 g11 g12 g13 g21 g22 g23 g31 g32 g33 * a3 =
    det3 a1 a2 a3 g21 g22 g23 g31 g32 g33 * g13 + det3 g11 g12 g13 a1 a2 a3 g31 g32 g33 * g23 +
    det3 g11 g12 g13 g21 g22 g23 a1 a2 a3 * g33 :=
  polyCheck_sound (lookup [a1, a2, a3, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, g11, g12, g13, g21, g22, g23, g31, g32, g33]) c_cramer3

/-- **Pairing determinant**: `det[αᵢ(xⱼ)] = vol*(α₁, α₂, α₃) · vol(x₁, x₂, x₃)`. -/
theorem pair_det3 : det3 (dot3 a1 a2 a3 g11 g12 g13) (dot3 a1 a2 a3 g21 g22 g23) (dot3 a1 a2 a3 g31 g32 g33) (dot3 b1 b2 b3 g11 g12 g13) (dot3 b1 b2 b3 g21 g22 g23) (dot3 b1 b2 b3 g31 g32 g33) (dot3 c1 c2 c3 g11 g12 g13) (dot3 c1 c2 c3 g21 g22 g23) (dot3 c1 c2 c3 g31 g32 g33) =
    det3 a1 a2 a3 b1 b2 b3 c1 c2 c3 * det3 g11 g12 g13 g21 g22 g23 g31 g32 g33 :=
  polyCheck_sound (lookup [a1, a2, a3, b1, b2, b3, c1, c2, c3, g11, g12, g13, g21, g22, g23, g31, g32, g33]) c_pairdet

end Frames

/-- Polarisation against the coordinate basis vectors (nondegeneracy). -/
theorem polG_e_a (z : Z8 K) : polG z ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ = z.d :=
  polyCheck_sound (lookup (toL z)) c_pol_a
theorem polG_e_x1 (z : Z8 K) : polG z ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ = -z.l1 :=
  polyCheck_sound (lookup (toL z)) c_pol_x1
theorem polG_e_x2 (z : Z8 K) : polG z ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ = -z.l2 :=
  polyCheck_sound (lookup (toL z)) c_pol_x2
theorem polG_e_x3 (z : Z8 K) : polG z ⟨𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩ = -z.l3 :=
  polyCheck_sound (lookup (toL z)) c_pol_x3
theorem polG_e_l1 (z : Z8 K) : polG z ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘⟩ = -z.x1 :=
  polyCheck_sound (lookup (toL z)) c_pol_l1
theorem polG_e_l2 (z : Z8 K) : polG z ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘⟩ = -z.x2 :=
  polyCheck_sound (lookup (toL z)) c_pol_l2
theorem polG_e_l3 (z : Z8 K) : polG z ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘⟩ = -z.x3 :=
  polyCheck_sound (lookup (toL z)) c_pol_l3
theorem polG_e_d (z : Z8 K) : polG z ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙⟩ = z.a :=
  polyCheck_sound (lookup (toL z)) c_pol_d

end Transfer

end Zorn
end LocalStar
end
