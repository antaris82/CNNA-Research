module

public import LocalStar.ZornLinearDerivations

@[expose] public section

/-!
# Task 36, Phase B — completeness of the `8 + 3 + 3` family of linear Zorn derivations

**Main theorem** (`linearDerivation_complete`).  For **every** map `D : Z4 → Z4` with
`LinearDerivation D` (additive, `QStar`-homogeneous, Leibniz for the existing oriented product
`zmul`) there are `S : LinT`, `ν : TT`, `β : TD` with `TraceZero S` and `D = derivFam S ν β`.
Together with the Task 35 injectivity `derivFam_injective` the parameters are **unique**
(`linearDerivation_unique`, `linearDerivation_existsUnique`), and they are given by the explicit
coordinate inverse `paramsOf` (`derivFam_paramsOf`, `paramsOf_derivFam`).

**Extraction from the basis values.**  For a linear derivation `D`:
* `S = sOfDer D` is the transverse block `x ↦ (D(0, x, 0, 0)).x` — an actual `LinT` (its additivity
  and homogeneity are inherited from those of `D`); its matrix consists of the transverse
  coordinates of `D (zBasis.x1)`, `D (zBasis.x2)`, `D (zBasis.x3)` (`mat_sOfDer`);
* `ν = −(D eL).x` and `β = (D eL).al` (`eL = zBasis.a`), matching the Task 35 convention
  `toZ8 (derivFam S ν β eL) = (0, −ν, β, 0)`.

**Proof.**  Linearity and `zBasis_span` reduce `D` to its coordinate matrix
`colsOf D` (the coordinates of the images of the eight basis vectors, `toZ8_apply`), and the
Leibniz law becomes the coordinate identity `leibG` for all coordinate tuples; `D oneZ = zeroZ`
(`derivation_one`) becomes `oneG`.  Each of the `64` matrix entries and the trace are then derived
from explicitly listed Leibniz identities on basis products (`(e_L, e_L)`, `(e_L, X_i)`,
`(X_i, e_{L*})`, `(Λ_j, e_L)`, `(e_{L*}, Λ_j)`, `(X_i, Λ_j)`, `(X₁, X₂)`) and the unit relation:
for every entry an explicit `±1` linear combination of these identities is verified by a
`PolyId` certificate (`lc_sound`).  The trace-zero condition comes from
`(X₁ X₂ = Λ₃)` and `(X₃ Λ₃ = e_L)`.  No division is used and the argument is valid over every
commutative ring (`coord_classification`).
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Coordinate matrix of a linear map -/

/-- The coordinates of the images of the eight basis vectors (`colsOf D).k = toZ8 (D zBasis.k)`. -/
def colsOf (D : Z4 → Z4) : Z8 (Z8 QStar) :=
  ⟨toZ8 (D zBasis.a), toZ8 (D zBasis.x1), toZ8 (D zBasis.x2), toZ8 (D zBasis.x3), toZ8 (D zBasis.l1),
   toZ8 (D zBasis.l2), toZ8 (D zBasis.l3), toZ8 (D zBasis.d)⟩

theorem map_lin8 {D : Z4 → Z4} (hD : LinearDerivation D) (c : Z8 QStar) (B : Z8 Z4) :
    D (lin8 c B) = lin8 c ⟨D B.a, D B.x1, D B.x2, D B.x3, D B.l1, D B.l2, D B.l3, D B.d⟩ := by
  unfold lin8
  rw [hD.map_add, hD.map_add, hD.map_add, hD.map_add, hD.map_add, hD.map_add, hD.map_add,
    hD.map_smul, hD.map_smul, hD.map_smul, hD.map_smul, hD.map_smul, hD.map_smul, hD.map_smul,
    hD.map_smul]

/-- **A linear map is its coordinate matrix**: `toZ8 (D z) = Σₖ zₖ · toZ8 (D (zBasis.k))`. -/
theorem toZ8_apply {D : Z4 → Z4} (hD : LinearDerivation D) (z : Z4) :
    toZ8 (D z) = lin8G (toZ8 z) (colsOf D) := by
  have e : D z = D (lin8 (toZ8 z) zBasis) := congrArg D (zBasis_span z)
  rw [e, map_lin8 hD]
  rfl

/-- The Leibniz law in coordinates, for all coordinate tuples. -/
theorem leibG {D : Z4 → Z4} (hD : LinearDerivation D) (p q : Z8 QStar) :
    lin8G (zmulG p q) (colsOf D) =
      addG (zmulG (lin8G p (colsOf D)) q) (zmulG p (lin8G q (colsOf D))) := by
  have e := congrArg toZ8 (hD.leibniz (ofZ8 p) (ofZ8 q))
  rw [toZ8_apply hD, toZ8_zmul, toZ8_ofZ8, toZ8_ofZ8, toZ8_add, toZ8_zmul, toZ8_zmul,
    toZ8_apply hD (ofZ8 p), toZ8_apply hD (ofZ8 q), toZ8_ofZ8, toZ8_ofZ8] at e
  exact e

/-- `D 1 = 0` in coordinates. -/
theorem oneG {D : Z4 → Z4} (hD : LinearDerivation D) :
    lin8G oneK (colsOf D) = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := by
  have e := congrArg toZ8 (derivation_one hD.leibniz)
  rw [toZ8_apply hD, toZ8_one] at e
  exact e

/-! ## Linear-combination certificates -/

/-- Selection of one of the eight coordinates. -/
inductive Sel : Type where
  | a | x1 | x2 | x3 | l1 | l2 | l3 | d

def Sel.get {α : Type} : Sel → Z8 α → α
  | Sel.a, z => z.a
  | Sel.x1, z => z.x1
  | Sel.x2, z => z.x2
  | Sel.x3, z => z.x3
  | Sel.l1, z => z.l1
  | Sel.l2, z => z.l2
  | Sel.l3, z => z.l3
  | Sel.d, z => z.d

/-- The symbolic coordinate matrix: `64` variables, column `k` at `8k, …, 8k+7`. -/
def symA : Z8 (Z8 PE) := ⟨symZ [], symZ o1, symZ o2, symZ o3, symZ o4, symZ o5, symZ o6, symZ o7⟩

/-- Symbolic basis tuples. -/
def uA : Z8 PE := ⟨PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩
def uX1 : Z8 PE := ⟨PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩
def uX2 : Z8 PE := ⟨PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩
def uX3 : Z8 PE := ⟨PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero, PE.zero⟩
def uL1 : Z8 PE := ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero, PE.zero⟩
def uL2 : Z8 PE := ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero, PE.zero⟩
def uL3 : Z8 PE := ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one, PE.zero⟩
def uD : Z8 PE := ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.one⟩

/-- The scalar equations available for the extraction: one coordinate of the Leibniz identity on a
pair of tuples, or one coordinate of `D 1 = 0`. -/
inductive Eqn : Type where
  | leib : Z8 PE → Z8 PE → Sel → Eqn
  | one : Sel → Eqn

def Eqn.lhs : Eqn → PE
  | Eqn.leib p q s => s.get (lin8G (zmulG p q) symA)
  | Eqn.one s => s.get (lin8G oneP symA)

def Eqn.rhs : Eqn → PE
  | Eqn.leib p q s => s.get (addG (zmulG (lin8G p symA) q) (zmulG p (lin8G q symA)))
  | Eqn.one _ => PE.zero

def lcL : List (PE × Eqn) → PE
  | [] => PE.zero
  | (c, e) :: es => c * e.lhs + lcL es

def lcR : List (PE × Eqn) → PE
  | [] => PE.zero
  | (c, e) :: es => c * e.rhs + lcR es

section LC

variable {K : Type} [CRing K] (ρ : TreeN → K)

theorem lc_eval (hv : ∀ e : Eqn, e.lhs.eval ρ = e.rhs.eval ρ) :
    (es : List (PE × Eqn)) → (lcL es).eval ρ = (lcR es).eval ρ
  | [] => rfl
  | (c, e) :: es => by
    show c.eval ρ * e.lhs.eval ρ + (lcL es).eval ρ = c.eval ρ * e.rhs.eval ρ + (lcR es).eval ρ
    rw [hv e, lc_eval hv es]

/-- **Linear-combination certificate**: if `t − f = Σ cᵢ (lhsᵢ − rhsᵢ)` as polynomials and every
listed equation holds at `ρ`, then `t = f` at `ρ`. -/
theorem lc_sound (hv : ∀ e : Eqn, e.lhs.eval ρ = e.rhs.eval ρ) {t f : PE} (es : List (PE × Eqn))
    (h : polyCheck (t + lcR es) (f + lcL es) = true) : t.eval ρ = f.eval ρ := by
  have e : t.eval ρ + (lcR es).eval ρ = f.eval ρ + (lcL es).eval ρ := polyCheck_sound ρ h
  rw [lc_eval ρ hv es] at e
  exact add_right_cancel e

omit [CRing K] in
theorem z8_ext' {z w : Z8 K} (ha : z.a = w.a) (h1 : z.x1 = w.x1) (h2 : z.x2 = w.x2)
    (h3 : z.x3 = w.x3) (h4 : z.l1 = w.l1) (h5 : z.l2 = w.l2) (h6 : z.l3 = w.l3) (hd : z.d = w.d) :
    z = w := by
  cases z
  cases w
  cases ha; cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases hd
  rfl

end LC

/-! ## The expected columns -/

/-- The symbolic transverse matrix `mᵢⱼ = (column x_j).x_i`. -/
def symMat : M3 PE :=
  ⟨symA.x1.x1, symA.x2.x1, symA.x3.x1, symA.x1.x2, symA.x2.x2, symA.x3.x2, symA.x1.x3, symA.x2.x3,
   symA.x3.x3⟩

/-- `famG` with the parameters read off `symA`: `ν = −(column a).x`, `β = (column a).l`. -/
def famS (z : Z8 PE) : Z8 PE :=
  famG PE.zero symMat (-symA.a.x1) (-symA.a.x2) (-symA.a.x3) symA.a.l1 symA.a.l2 symA.a.l3 z

def expA : Z8 (Z8 PE) := ⟨famS uA, famS uX1, famS uX2, famS uX3, famS uL1, famS uL2, famS uL3, famS uD⟩

section Cols

variable {K : Type} [CRing K] (ρ : TreeN → K) (hv : ∀ e : Eqn, e.lhs.eval ρ = e.rhs.eval ρ)
include hv

theorem col_a_eq : evZ ρ symA.a = evZ ρ expA.a :=
  z8_ext
    (lc_sound ρ hv (t := symA.a.a) (f := expA.a.a) [(-PE.one, Eqn.leib uA uA Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.a.x1) (f := expA.a.x1) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.a.x2) (f := expA.a.x2) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.a.x3) (f := expA.a.x3) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.a.l1) (f := expA.a.l1) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.a.l2) (f := expA.a.l2) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.a.l3) (f := expA.a.l3) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.a.d) (f := expA.a.d) [(PE.one, Eqn.leib uA uA Sel.d)] (by decide +kernel))

theorem col_x1_eq : evZ ρ symA.x1 = evZ ρ expA.x1 :=
  z8_ext
    (lc_sound ρ hv (t := symA.x1.a) (f := expA.x1.a) [(PE.one, Eqn.leib uX1 uD Sel.a), (PE.one, Eqn.one Sel.l1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x1.x1) (f := expA.x1.x1) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x1.x2) (f := expA.x1.x2) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x1.x3) (f := expA.x1.x3) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x1.l1) (f := expA.x1.l1) [(PE.one, Eqn.leib uA uX1 Sel.l1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x1.l2) (f := expA.x1.l2) [(PE.one, Eqn.leib uA uX1 Sel.l2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x1.l3) (f := expA.x1.l3) [(PE.one, Eqn.leib uA uX1 Sel.l3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x1.d) (f := expA.x1.d) [(PE.one, Eqn.leib uA uX1 Sel.d)] (by decide +kernel))

theorem col_x2_eq : evZ ρ symA.x2 = evZ ρ expA.x2 :=
  z8_ext
    (lc_sound ρ hv (t := symA.x2.a) (f := expA.x2.a) [(PE.one, Eqn.leib uX2 uD Sel.a), (PE.one, Eqn.one Sel.l2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x2.x1) (f := expA.x2.x1) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x2.x2) (f := expA.x2.x2) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x2.x3) (f := expA.x2.x3) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x2.l1) (f := expA.x2.l1) [(PE.one, Eqn.leib uA uX2 Sel.l1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x2.l2) (f := expA.x2.l2) [(PE.one, Eqn.leib uA uX2 Sel.l2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x2.l3) (f := expA.x2.l3) [(PE.one, Eqn.leib uA uX2 Sel.l3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x2.d) (f := expA.x2.d) [(PE.one, Eqn.leib uA uX2 Sel.d)] (by decide +kernel))

theorem col_x3_eq : evZ ρ symA.x3 = evZ ρ expA.x3 :=
  z8_ext
    (lc_sound ρ hv (t := symA.x3.a) (f := expA.x3.a) [(PE.one, Eqn.leib uX3 uD Sel.a), (PE.one, Eqn.one Sel.l3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x3.x1) (f := expA.x3.x1) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x3.x2) (f := expA.x3.x2) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x3.x3) (f := expA.x3.x3) [] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x3.l1) (f := expA.x3.l1) [(PE.one, Eqn.leib uA uX3 Sel.l1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x3.l2) (f := expA.x3.l2) [(PE.one, Eqn.leib uA uX3 Sel.l2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x3.l3) (f := expA.x3.l3) [(PE.one, Eqn.leib uA uX3 Sel.l3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.x3.d) (f := expA.x3.d) [(PE.one, Eqn.leib uA uX3 Sel.d)] (by decide +kernel))

theorem col_l1_eq : evZ ρ symA.l1 = evZ ρ expA.l1 :=
  z8_ext
    (lc_sound ρ hv (t := symA.l1.a) (f := expA.l1.a) [(PE.one, Eqn.leib uD uL1 Sel.a), (PE.one, Eqn.one Sel.x1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l1.x1) (f := expA.l1.x1) [(PE.one, Eqn.leib uL1 uA Sel.x1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l1.x2) (f := expA.l1.x2) [(PE.one, Eqn.leib uL1 uA Sel.x2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l1.x3) (f := expA.l1.x3) [(PE.one, Eqn.leib uL1 uA Sel.x3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l1.l1) (f := expA.l1.l1) [(-PE.one, Eqn.leib uX1 uL1 Sel.a), (-PE.one, Eqn.leib uA uA Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l1.l2) (f := expA.l1.l2) [(-PE.one, Eqn.leib uX2 uL1 Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l1.l3) (f := expA.l1.l3) [(-PE.one, Eqn.leib uX3 uL1 Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l1.d) (f := expA.l1.d) [(PE.one, Eqn.leib uL1 uA Sel.d)] (by decide +kernel))

theorem col_l2_eq : evZ ρ symA.l2 = evZ ρ expA.l2 :=
  z8_ext
    (lc_sound ρ hv (t := symA.l2.a) (f := expA.l2.a) [(PE.one, Eqn.leib uD uL2 Sel.a), (PE.one, Eqn.one Sel.x2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l2.x1) (f := expA.l2.x1) [(PE.one, Eqn.leib uL2 uA Sel.x1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l2.x2) (f := expA.l2.x2) [(PE.one, Eqn.leib uL2 uA Sel.x2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l2.x3) (f := expA.l2.x3) [(PE.one, Eqn.leib uL2 uA Sel.x3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l2.l1) (f := expA.l2.l1) [(-PE.one, Eqn.leib uX1 uL2 Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l2.l2) (f := expA.l2.l2) [(-PE.one, Eqn.leib uX2 uL2 Sel.a), (-PE.one, Eqn.leib uA uA Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l2.l3) (f := expA.l2.l3) [(-PE.one, Eqn.leib uX3 uL2 Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l2.d) (f := expA.l2.d) [(PE.one, Eqn.leib uL2 uA Sel.d)] (by decide +kernel))

theorem col_l3_eq : evZ ρ symA.l3 = evZ ρ expA.l3 :=
  z8_ext
    (lc_sound ρ hv (t := symA.l3.a) (f := expA.l3.a) [(PE.one, Eqn.leib uD uL3 Sel.a), (PE.one, Eqn.one Sel.x3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l3.x1) (f := expA.l3.x1) [(PE.one, Eqn.leib uL3 uA Sel.x1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l3.x2) (f := expA.l3.x2) [(PE.one, Eqn.leib uL3 uA Sel.x2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l3.x3) (f := expA.l3.x3) [(PE.one, Eqn.leib uL3 uA Sel.x3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l3.l1) (f := expA.l3.l1) [(-PE.one, Eqn.leib uX1 uL3 Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l3.l2) (f := expA.l3.l2) [(-PE.one, Eqn.leib uX2 uL3 Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l3.l3) (f := expA.l3.l3) [(-PE.one, Eqn.leib uX3 uL3 Sel.a), (-PE.one, Eqn.leib uA uA Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.l3.d) (f := expA.l3.d) [(PE.one, Eqn.leib uL3 uA Sel.d)] (by decide +kernel))

theorem col_d_eq : evZ ρ symA.d = evZ ρ expA.d :=
  z8_ext
    (lc_sound ρ hv (t := symA.d.a) (f := expA.d.a) [(PE.one, Eqn.one Sel.a), (PE.one, Eqn.leib uA uA Sel.a)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.d.x1) (f := expA.d.x1) [(PE.one, Eqn.one Sel.x1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.d.x2) (f := expA.d.x2) [(PE.one, Eqn.one Sel.x2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.d.x3) (f := expA.d.x3) [(PE.one, Eqn.one Sel.x3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.d.l1) (f := expA.d.l1) [(PE.one, Eqn.one Sel.l1)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.d.l2) (f := expA.d.l2) [(PE.one, Eqn.one Sel.l2)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.d.l3) (f := expA.d.l3) [(PE.one, Eqn.one Sel.l3)] (by decide +kernel))
    (lc_sound ρ hv (t := symA.d.d) (f := expA.d.d) [(PE.one, Eqn.one Sel.d), (-PE.one, Eqn.leib uA uA Sel.d)] (by decide +kernel))

/-- **Trace zero** from `(X₁ X₂ = Λ₃)`, `(X₃ Λ₃ = e_L)` and `(e_L e_L = e_L)`. -/
theorem trace_eq : (symA.x1.x1 + symA.x2.x2 + symA.x3.x3).eval ρ = PE.zero.eval ρ :=
  lc_sound ρ hv [(-PE.one, Eqn.leib uX1 uX2 Sel.l3), (-PE.one, Eqn.leib uX3 uL3 Sel.a),
    (-PE.one, Eqn.leib uA uA Sel.a)] (by decide +kernel)

end Cols

/-! ## The coordinate classification (every commutative ring) -/

/-- Evaluation of a symbolic coordinate matrix. -/
def evZZ {K : Type} [CRing K] (ρ : TreeN → K) (A : Z8 (Z8 PE)) : Z8 (Z8 K) :=
  ⟨evZ ρ A.a, evZ ρ A.x1, evZ ρ A.x2, evZ ρ A.x3, evZ ρ A.l1, evZ ρ A.l2, evZ ρ A.l3, evZ ρ A.d⟩

/-- The transverse matrix read off a coordinate matrix: `mᵢⱼ = (column x_j).x_i`. -/
def matOf {K : Type} (A : Z8 (Z8 K)) : M3 K :=
  ⟨A.x1.x1, A.x2.x1, A.x3.x1, A.x1.x2, A.x2.x2, A.x3.x2, A.x1.x3, A.x2.x3, A.x3.x3⟩

def sP : Z8 PE := symZ o8

theorem cB_lin : checkZ (lin8G sP expA)
    (famG PE.zero symMat (-symA.a.x1) (-symA.a.x2) (-symA.a.x3) symA.a.l1 symA.a.l2 symA.a.l3 sP) = true := by
  decide +kernel

section Classification

variable {K : Type} [CRing K]

theorem eval_get (ρ : TreeN → K) (s : Sel) (X : Z8 PE) : (s.get X).eval ρ = s.get (evZ ρ X) := by
  cases s <;> rfl

theorem get_zero (s : Sel) : s.get (⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ : Z8 K) = 𝟘 := by
  cases s <;> rfl

/-- The valuation placing a coordinate matrix at `0..63` and a tuple at `64..71`. -/
def valA (A : Z8 (Z8 K)) (p : Z8 K) : TreeN → K := valT [A.a, A.x1, A.x2, A.x3, A.l1, A.l2, A.l3, A.d, p]

theorem valid_of (A : Z8 (Z8 K)) (p : Z8 K)
    (hL : ∀ p q : Z8 K, lin8G (zmulG p q) A = addG (zmulG (lin8G p A) q) (zmulG p (lin8G q A)))
    (hO : lin8G oneK A = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩) :
    ∀ e : Eqn, e.lhs.eval (valA A p) = e.rhs.eval (valA A p)
  | Eqn.leib p' q' s => by
    show (s.get (lin8G (zmulG p' q') symA)).eval (valA A p) =
      (s.get (addG (zmulG (lin8G p' symA) q') (zmulG p' (lin8G q' symA)))).eval (valA A p)
    rw [eval_get, eval_get]
    exact congrArg (Sel.get s) (hL (evZ (valA A p) p') (evZ (valA A p) q'))
  | Eqn.one s => by
    show (s.get (lin8G oneP symA)).eval (valA A p) = 𝟘
    rw [eval_get]
    exact (congrArg (Sel.get s) hO).trans (get_zero s)

/-- **Coordinate classification of derivations** (over any commutative ring `K`): if a coordinate
matrix `A` satisfies the Leibniz law for `zmulG` on all tuples and kills the unit, then it is the
matrix of `famG 0 M ν β` with `M = matOf A` (trace zero), `ν = −(column a).x`, `β = (column a).l`. -/
theorem coord_classification (A : Z8 (Z8 K))
    (hL : ∀ p q : Z8 K, lin8G (zmulG p q) A = addG (zmulG (lin8G p A) q) (zmulG p (lin8G q A)))
    (hO : lin8G oneK A = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩) :
    (∀ p : Z8 K, lin8G p A = famG 𝟘 (matOf A) (-A.a.x1) (-A.a.x2) (-A.a.x3) A.a.l1 A.a.l2 A.a.l3 p) ∧
    tr3 (matOf A) = 𝟘 := by
  constructor
  · intro p
    have hv := valid_of A p hL hO
    have eA : A = evZZ (valA A p) expA := by
      show evZZ (valA A p) symA = evZZ (valA A p) expA
      unfold evZZ
      rw [col_a_eq _ hv, col_x1_eq _ hv, col_x2_eq _ hv, col_x3_eq _ hv, col_l1_eq _ hv,
        col_l2_eq _ hv, col_l3_eq _ hv, col_d_eq _ hv]
    have e := eqZ_of_check (valA A p) cB_lin
    have e2 : lin8G p (evZZ (valA A p) expA) =
        famG 𝟘 (matOf A) (-A.a.x1) (-A.a.x2) (-A.a.x3) A.a.l1 A.a.l2 A.a.l3 p := e
    rw [← eA] at e2
    exact e2
  · exact trace_eq (valA A ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩) (valid_of A _ hL hO)

end Classification

/-! ## Parameters of a linear map, read off its basis values -/

/-- The transverse vector `(0, x, 0, 0)`. -/
def inT (x : TT) : Z4 := ⟨𝟘, x, zeroD, 𝟘⟩

theorem inT_add (x y : TT) : inT (addT x y) = addZ (inT x) (inT y) :=
  Z4_ext (z8_ext (add_zero 𝟘).symm rfl rfl rfl (add_zero 𝟘).symm (add_zero 𝟘).symm (add_zero 𝟘).symm
    (add_zero 𝟘).symm)

theorem inT_smul (c : QStar) (x : TT) : inT (smulT c x) = smulZ c (inT x) :=
  Z4_ext (z8_ext (mul_zero c).symm rfl rfl rfl (mul_zero c).symm (mul_zero c).symm (mul_zero c).symm
    (mul_zero c).symm)

/-- **The transverse block of an additive, homogeneous map** `x ↦ (D(0, x, 0, 0)).x`, as an actual
`QStar`-linear operator on `T`. -/
def sOfDer (D : Z4 → Z4) (hadd : ∀ z w, D (addZ z w) = addZ (D z) (D w))
    (hsm : ∀ (c : QStar) (z : Z4), D (smulZ c z) = smulZ c (D z)) : LinT where
  fn := fun x => (D (inT x)).x
  map_add := fun x y => by rw [inT_add, hadd]; rfl
  map_smul := fun c x => by rw [inT_smul, hsm]; rfl

/-- `ν = −(D e_L).x`. -/
def nuOfDer (D : Z4 → Z4) : TT := negT (D eL).x

/-- `β = (D e_L).al`. -/
def beOfDer (D : Z4 → Z4) : TD := (D eL).al

/-- The matrix of the extracted operator is formed by the transverse coordinates of
`D (zBasis.x1)`, `D (zBasis.x2)`, `D (zBasis.x3)`. -/
theorem mat_sOfDer (D : Z4 → Z4) (hadd : ∀ z w, D (addZ z w) = addZ (D z) (D w))
    (hsm : ∀ (c : QStar) (z : Z4), D (smulZ c z) = smulZ c (D z)) :
    mat (sOfDer D hadd hsm) = matOf (colsOf D) := rfl

/-- **The extracted operator has trace zero** (from the Leibniz law on `X₁ X₂`, `X₃ Λ₃`, `e_L e_L`). -/
theorem traceZero_sOfDer {D : Z4 → Z4} (hD : LinearDerivation D) :
    TraceZero (sOfDer D hD.map_add hD.map_smul) :=
  (coord_classification (colsOf D) (leibG hD) (oneG hD)).2

/-- **Completeness, explicit form**: every linear derivation equals the family member with the
extracted parameters. -/
theorem eq_derivFam_of_linearDerivation {D : Z4 → Z4} (hD : LinearDerivation D) :
    D = derivFam (sOfDer D hD.map_add hD.map_smul) (nuOfDer D) (beOfDer D) := by
  funext z
  apply Z4_ext
  rw [toZ8_apply hD, toZ8_derivFam]
  exact (coord_classification (colsOf D) (leibG hD) (oneG hD)).1 (toZ8 z)

/-- **Main theorem (surjectivity).**  Every `QStar`-linear derivation of the oriented Zorn product is
`derivFam S ν β` for some trace-zero `S : LinT`, `ν : TT`, `β : TD`. -/
theorem linearDerivation_complete (D : Z4 → Z4) (hD : LinearDerivation D) :
    ∃ S : LinT, ∃ ν : TT, ∃ β : TD, TraceZero S ∧ D = derivFam S ν β :=
  ⟨sOfDer D hD.map_add hD.map_smul, nuOfDer D, beOfDer D, traceZero_sOfDer hD,
    eq_derivFam_of_linearDerivation hD⟩

/-- **Uniqueness of the parameters.** -/
theorem linearDerivation_unique {D : Z4 → Z4} {S S' : LinT} {ν ν' : TT} {β β' : TD}
    (h : D = derivFam S ν β) (h' : D = derivFam S' ν' β') : S = S' ∧ ν = ν' ∧ β = β' :=
  derivFam_injective (h.symm.trans h')

/-! ## The parameter carrier and the explicit inverse -/

/-- The fourteen-parameter carrier `{S : LinT // TraceZero S} × TT × TD`. -/
structure DerParam where
  S : LinT
  hS : TraceZero S
  nu : TT
  be : TD

theorem DerParam.ext' {P Q : DerParam} (hS : P.S = Q.S) (hn : P.nu = Q.nu) (hb : P.be = Q.be) : P = Q := by
  cases P with
  | mk S h n b =>
    cases Q with
    | mk S' h' n' b' =>
      cases hS
      cases hn
      cases hb
      rfl

/-- The derivation of a parameter triple. -/
def DerParam.der (P : DerParam) : Z4 → Z4 := derivFam P.S P.nu P.be

theorem DerParam.der_linear (P : DerParam) : LinearDerivation P.der :=
  derivFam_linearDerivation P.hS P.nu P.be

/-- The carrier of all `QStar`-linear derivations. -/
def LinDer : Type := {D : Z4 → Z4 // LinearDerivation D}

theorem LinDer.ext' {D E : LinDer} (h : D.1 = E.1) : D = E := Subtype.ext h

/-- `derivFam` as a map of carriers. -/
def toLinDer (P : DerParam) : LinDer := ⟨P.der, P.der_linear⟩

/-- **The explicit inverse**: the parameters of a linear derivation, read off its basis values. -/
def paramsOf (D : LinDer) : DerParam :=
  ⟨sOfDer D.1 D.2.map_add D.2.map_smul, traceZero_sOfDer D.2, nuOfDer D.1, beOfDer D.1⟩

/-- Right inverse: `derivFam (paramsOf D) = D` (surjectivity). -/
theorem toLinDer_paramsOf (D : LinDer) : toLinDer (paramsOf D) = D :=
  LinDer.ext' (eq_derivFam_of_linearDerivation D.2).symm

/-- Left inverse: `paramsOf (derivFam P) = P` (uses `derivFam_injective`). -/
theorem paramsOf_toLinDer (P : DerParam) : paramsOf (toLinDer P) = P := by
  have e := eq_derivFam_of_linearDerivation (toLinDer P).2
  obtain ⟨h1, h2, h3⟩ := derivFam_injective e.symm
  exact DerParam.ext' h1 h2 h3

/-- **Unique existence**: every linear derivation has exactly one parameter triple. -/
theorem linearDerivation_existsUnique (D : Z4 → Z4) (hD : LinearDerivation D) :
    ∃ P : DerParam, D = P.der ∧ ∀ Q : DerParam, D = Q.der → Q = P := by
  refine ⟨paramsOf ⟨D, hD⟩, eq_derivFam_of_linearDerivation hD, fun Q hQ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := linearDerivation_unique hQ (eq_derivFam_of_linearDerivation hD)
  exact DerParam.ext' h1 h2 h3

/-! ## Phase C — the fourteen-parameter Lie algebra -/

/-! ### Linear operations on the parameter carrier -/

def DerParam.add (P Q : DerParam) : DerParam := ⟨addL P.S Q.S, traceZero_add P.hS Q.hS, addT P.nu Q.nu, addD P.be Q.be⟩
def DerParam.neg (P : DerParam) : DerParam := ⟨negL P.S, traceZero_neg P.hS, negT P.nu, negD P.be⟩
def DerParam.smul (c : QStar) (P : DerParam) : DerParam :=
  ⟨smulL c P.S, traceZero_smul c P.hS, smulT c P.nu, smulD c P.be⟩
def DerParam.zero : DerParam := ⟨zeroL, traceZero_zero, zeroT, zeroD⟩

/-- **The transported bracket** of `(S, ν, β)` and `(U, μ, γ)`:
`S' = [S, U] + sOf(ν, γ) − sOf(μ, β)`, `ν' = S μ − U ν − 2 crossDD(β, γ)`,
`β' = −γ ∘ S + β ∘ U + 2 crossTT(ν, μ)`. -/
def DerParam.bracket (P Q : DerParam) : DerParam :=
  ⟨addL (addL (commL P.S Q.S) (sOf P.nu Q.be)) (negL (sOf Q.nu P.be)),
   traceZero_add (traceZero_add (traceZero_comm P.S Q.S) (trT_sOf P.nu Q.be)) (traceZero_neg (trT_sOf Q.nu P.be)),
   addT (addT (P.S.fn Q.nu) (negT (Q.S.fn P.nu))) (smulT (-(𝟙 + 𝟙)) (crossDD P.be Q.be)),
   addD (addD (negD (precD P.S Q.be)) (precD Q.S P.be)) (smulD (𝟙 + 𝟙) (crossTT P.nu Q.nu))⟩

/-! ### Certificates for the parameter operations -/

def w17 : TreeN := vs o2
def w18 : TreeN := vs w17
def w19 : TreeN := vs w18
def w20 : TreeN := vs w19
def w21 : TreeN := vs w20
def w22 : TreeN := vs w21
def w23 : TreeN := vs w22
def w24 : TreeN := vs w23
def w25 : TreeN := vs w24
def w26 : TreeN := vs w25
def w27 : TreeN := vs w26
def w28 : TreeN := vs w27
def w29 : TreeN := vs w28

def pN1 : PE := PE.var w17
def pN2 : PE := PE.var w18
def pN3 : PE := PE.var w19
def pB1 : PE := PE.var w20
def pB2 : PE := PE.var w21
def pB3 : PE := PE.var w22
def qN1 : PE := PE.var w23
def qN2 : PE := PE.var w24
def qN3 : PE := PE.var w25
def qB1 : PE := PE.var w26
def qB2 : PE := PE.var w27
def qB3 : PE := PE.var w28
def sMP : M3 PE := symM o1
def sMQ : M3 PE := symM w29
def sMP0 : M3 PE := symM0 o1
def sMQ0 : M3 PE := symM0 w29
def cS : PE := PE.var (sh8 (vs w29))

/-- Valuation `z` (0–7), `M` (8–16), `ν, β, μ, γ` (17–28), `N` (29–37), `c` (38). -/
def valPQ {K : Type} [CRing K] (z : Z8 K) (M : M3 K) (n1 n2 n3 b1 b2 b3 m1 m2 m3 g1 g2 g3 : K) (N : M3 K)
    (c : K) : TreeN → K :=
  lookup (toL z ++ (mToL M ++ ([n1, n2, n3, b1, b2, b3, m1, m2, m3, g1, g2, g3] ++ (mToL N ++ [c]))))

def famP (z : Z8 PE) : Z8 PE := famG PE.zero sMP pN1 pN2 pN3 pB1 pB2 pB3 z
def famQ (z : Z8 PE) : Z8 PE := famG PE.zero sMQ qN1 qN2 qN3 qB1 qB2 qB3 z
def famP0 (z : Z8 PE) : Z8 PE := famG PE.zero sMP0 pN1 pN2 pN3 pB1 pB2 pB3 z
def famQ0 (z : Z8 PE) : Z8 PE := famG PE.zero sMQ0 qN1 qN2 qN3 qB1 qB2 qB3 z

theorem cC_add : checkZ (famG PE.zero (maddG sMP sMQ) (pN1 + qN1) (pN2 + qN2) (pN3 + qN3) (pB1 + qB1)
    (pB2 + qB2) (pB3 + qB3) t0) (addG (famP t0) (famQ t0)) = true := by decide +kernel
theorem cC_neg : checkZ (famG PE.zero (mnegG sMP) (-pN1) (-pN2) (-pN3) (-pB1) (-pB2) (-pB3) t0)
    (negG (famP t0)) = true := by decide +kernel
theorem cC_smul : checkZ (famG PE.zero (msmulG cS sMP) (cS * pN1) (cS * pN2) (cS * pN3) (cS * pB1)
    (cS * pB2) (cS * pB3) t0) (smulG cS (famP t0)) = true := by decide +kernel
theorem cC_zero : checkZ (famG PE.zero ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero,
    PE.zero, PE.zero⟩ PE.zero PE.zero PE.zero PE.zero PE.zero PE.zero t0) zP = true := by decide +kernel

/-- Coordinates of the bracket (generic). -/
def brMG {α : Type} [Add α] [Mul α] [Neg α] (zr o : α) (M N : M3 α) (n1 n2 n3 b1 b2 b3 m1 m2 m3 g1 g2 g3 : α) :
    M3 α :=
  maddG (maddG (mcommG M N) (sMatG zr o n1 n2 n3 g1 g2 g3)) (mnegG (sMatG zr o m1 m2 m3 b1 b2 b3))

theorem cC_bracket : checkZ
    (famG PE.zero (brMG PE.zero PE.one sMP0 sMQ0 pN1 pN2 pN3 pB1 pB2 pB3 qN1 qN2 qN3 qB1 qB2 qB3)
      ((mvA1 sMP0 qN1 qN2 qN3 + -mvA1 sMQ0 pN1 pN2 pN3) + -(PE.one + PE.one) * crs pB2 pB3 qB2 qB3)
      ((mvA2 sMP0 qN1 qN2 qN3 + -mvA2 sMQ0 pN1 pN2 pN3) + -(PE.one + PE.one) * crs pB3 pB1 qB3 qB1)
      ((mvA3 sMP0 qN1 qN2 qN3 + -mvA3 sMQ0 pN1 pN2 pN3) + -(PE.one + PE.one) * crs pB1 pB2 qB1 qB2)
      ((-dot3 qB1 qB2 qB3 sMP0.m11 sMP0.m21 sMP0.m31 + dot3 pB1 pB2 pB3 sMQ0.m11 sMQ0.m21 sMQ0.m31) +
        (PE.one + PE.one) * crs pN2 pN3 qN2 qN3)
      ((-dot3 qB1 qB2 qB3 sMP0.m12 sMP0.m22 sMP0.m32 + dot3 pB1 pB2 pB3 sMQ0.m12 sMQ0.m22 sMQ0.m32) +
        (PE.one + PE.one) * crs pN3 pN1 qN3 qN1)
      ((-dot3 qB1 qB2 qB3 sMP0.m13 sMP0.m23 sMP0.m33 + dot3 pB1 pB2 pB3 sMQ0.m13 sMQ0.m23 sMQ0.m33) +
        (PE.one + PE.one) * crs pN1 pN2 qN1 qN2) t0)
    (addG (famP0 (famQ0 t0)) (negG (famQ0 (famP0 t0)))) = true := by decide +kernel

/-! ### Coordinates of the operations -/

theorem mat_bracket (P Q : DerParam) : mat (P.bracket Q).S =
    brMG 𝟘 𝟙 (mat P.S) (mat Q.S) (cx P.nu t3a) (cx P.nu t3b) (cx P.nu t3c) (cl P.be t3a) (cl P.be t3b)
      (cl P.be t3c) (cx Q.nu t3a) (cx Q.nu t3b) (cx Q.nu t3c) (cl Q.be t3a) (cl Q.be t3b) (cl Q.be t3c) := by
  show mat (addL (addL (commL P.S Q.S) (sOf P.nu Q.be)) (negL (sOf Q.nu P.be))) = _
  rw [mat_addL, mat_addL, mat_commL, mat_sOf, mat_negL, mat_sOf]
  rfl

theorem cx_bracket_a (P Q : DerParam) : cx (P.bracket Q).nu t3a =
    (mvA1 (mat P.S) (cx Q.nu t3a) (cx Q.nu t3b) (cx Q.nu t3c) + -mvA1 (mat Q.S) (cx P.nu t3a) (cx P.nu t3b) (cx P.nu t3c)) +
      -(𝟙 + 𝟙) * crs (cl P.be t3b) (cl P.be t3c) (cl Q.be t3b) (cl Q.be t3c) := by
  show (cx (P.S.fn Q.nu) t3a + -cx (Q.S.fn P.nu) t3a) + -(𝟙 + 𝟙) * cx (crossDD P.be Q.be) t3a = _
  rw [cx_apply P.S, cx_apply Q.S]
  unfold crossDD
  rw [cx_mkT_a]
  rfl

theorem cx_bracket_b (P Q : DerParam) : cx (P.bracket Q).nu t3b =
    (mvA2 (mat P.S) (cx Q.nu t3a) (cx Q.nu t3b) (cx Q.nu t3c) + -mvA2 (mat Q.S) (cx P.nu t3a) (cx P.nu t3b) (cx P.nu t3c)) +
      -(𝟙 + 𝟙) * crs (cl P.be t3c) (cl P.be t3a) (cl Q.be t3c) (cl Q.be t3a) := by
  show (cx (P.S.fn Q.nu) t3b + -cx (Q.S.fn P.nu) t3b) + -(𝟙 + 𝟙) * cx (crossDD P.be Q.be) t3b = _
  rw [cx_apply P.S, cx_apply Q.S]
  unfold crossDD
  rw [cx_mkT_b]
  rfl

theorem cx_bracket_c (P Q : DerParam) : cx (P.bracket Q).nu t3c =
    (mvA3 (mat P.S) (cx Q.nu t3a) (cx Q.nu t3b) (cx Q.nu t3c) + -mvA3 (mat Q.S) (cx P.nu t3a) (cx P.nu t3b) (cx P.nu t3c)) +
      -(𝟙 + 𝟙) * crs (cl P.be t3a) (cl P.be t3b) (cl Q.be t3a) (cl Q.be t3b) := by
  show (cx (P.S.fn Q.nu) t3c + -cx (Q.S.fn P.nu) t3c) + -(𝟙 + 𝟙) * cx (crossDD P.be Q.be) t3c = _
  rw [cx_apply P.S, cx_apply Q.S]
  unfold crossDD
  rw [cx_mkT_c]
  rfl

theorem cl_bracket_a (P Q : DerParam) : cl (P.bracket Q).be t3a =
    (-dot3 (cl Q.be t3a) (cl Q.be t3b) (cl Q.be t3c) (mat P.S).m11 (mat P.S).m21 (mat P.S).m31 +
      dot3 (cl P.be t3a) (cl P.be t3b) (cl P.be t3c) (mat Q.S).m11 (mat Q.S).m21 (mat Q.S).m31) +
      (𝟙 + 𝟙) * crs (cx P.nu t3b) (cx P.nu t3c) (cx Q.nu t3b) (cx Q.nu t3c) := by
  show (-(Q.be.fn (P.S.fn (fT t3a))) + P.be.fn (Q.S.fn (fT t3a))) + (𝟙 + 𝟙) * cl (crossTT P.nu Q.nu) t3a = _
  rw [evalD Q.be, evalD P.be, cl_crossTT_a]
  rfl

theorem cl_bracket_b (P Q : DerParam) : cl (P.bracket Q).be t3b =
    (-dot3 (cl Q.be t3a) (cl Q.be t3b) (cl Q.be t3c) (mat P.S).m12 (mat P.S).m22 (mat P.S).m32 +
      dot3 (cl P.be t3a) (cl P.be t3b) (cl P.be t3c) (mat Q.S).m12 (mat Q.S).m22 (mat Q.S).m32) +
      (𝟙 + 𝟙) * crs (cx P.nu t3c) (cx P.nu t3a) (cx Q.nu t3c) (cx Q.nu t3a) := by
  show (-(Q.be.fn (P.S.fn (fT t3b))) + P.be.fn (Q.S.fn (fT t3b))) + (𝟙 + 𝟙) * cl (crossTT P.nu Q.nu) t3b = _
  rw [evalD Q.be, evalD P.be, cl_crossTT_b]
  rfl

theorem cl_bracket_c (P Q : DerParam) : cl (P.bracket Q).be t3c =
    (-dot3 (cl Q.be t3a) (cl Q.be t3b) (cl Q.be t3c) (mat P.S).m13 (mat P.S).m23 (mat P.S).m33 +
      dot3 (cl P.be t3a) (cl P.be t3b) (cl P.be t3c) (mat Q.S).m13 (mat Q.S).m23 (mat Q.S).m33) +
      (𝟙 + 𝟙) * crs (cx P.nu t3a) (cx P.nu t3b) (cx Q.nu t3a) (cx Q.nu t3b) := by
  show (-(Q.be.fn (P.S.fn (fT t3c))) + P.be.fn (Q.S.fn (fT t3c))) + (𝟙 + 𝟙) * cl (crossTT P.nu Q.nu) t3c = _
  rw [evalD Q.be, evalD P.be, cl_crossTT_c]
  rfl

/-! ### `derivFam` intertwines the operations -/

theorem DerParam.der_add (P Q : DerParam) : (P.add Q).der = addDer P.der Q.der := by
  funext z
  apply Z4_ext
  show toZ8 (derivFam (addL P.S Q.S) (addT P.nu Q.nu) (addD P.be Q.be) z) =
    toZ8 (addZ (derivFam P.S P.nu P.be z) (derivFam Q.S Q.nu Q.be z))
  rw [toZ8_add, toZ8_derivFam (addL P.S Q.S), toZ8_derivFam P.S, toZ8_derivFam Q.S, mat_addL]
  exact eqZ_of_check (valPQ (toZ8 z) (mat P.S) (cx P.nu t3a) (cx P.nu t3b) (cx P.nu t3c) (cl P.be t3a)
    (cl P.be t3b) (cl P.be t3c) (cx Q.nu t3a) (cx Q.nu t3b) (cx Q.nu t3c) (cl Q.be t3a) (cl Q.be t3b)
    (cl Q.be t3c) (mat Q.S) 𝟘) cC_add

theorem DerParam.der_neg (P : DerParam) : P.neg.der = negDer P.der := by
  funext z
  apply Z4_ext
  show toZ8 (derivFam (negL P.S) (negT P.nu) (negD P.be) z) = toZ8 (negZ (derivFam P.S P.nu P.be z))
  rw [toZ8_neg, toZ8_derivFam (negL P.S), toZ8_derivFam P.S, mat_negL]
  exact eqZ_of_check (valPQ (toZ8 z) (mat P.S) (cx P.nu t3a) (cx P.nu t3b) (cx P.nu t3c) (cl P.be t3a)
    (cl P.be t3b) (cl P.be t3c) 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 (mat P.S) 𝟘) cC_neg

theorem DerParam.der_smul (c : QStar) (P : DerParam) : (P.smul c).der = smulDer c P.der := by
  funext z
  apply Z4_ext
  show toZ8 (derivFam (smulL c P.S) (smulT c P.nu) (smulD c P.be) z) = toZ8 (smulZ c (derivFam P.S P.nu P.be z))
  rw [toZ8_smul, toZ8_derivFam (smulL c P.S), toZ8_derivFam P.S, mat_smulL]
  exact eqZ_of_check (valPQ (toZ8 z) (mat P.S) (cx P.nu t3a) (cx P.nu t3b) (cx P.nu t3c) (cl P.be t3a)
    (cl P.be t3b) (cl P.be t3c) 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 (mat P.S) c) cC_smul

theorem DerParam.der_zero : DerParam.zero.der = zeroDer := by
  funext z
  apply Z4_ext
  show toZ8 (derivFam zeroL zeroT zeroD z) = toZ8 zeroZ
  rw [toZ8_derivFam, mat_zeroL]
  exact eqZ_of_check (valPQ (toZ8 z) (mat zeroL) 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 (mat zeroL) 𝟘) cC_zero

/-- **The parameter bracket is carried to the operator commutator**:
`derivFam [P, Q] = [derivFam P, derivFam Q]` (as maps `Z4 → Z4`). -/
theorem DerParam.der_bracket (P Q : DerParam) : (P.bracket Q).der = commD P.der Q.der := by
  funext z
  apply Z4_ext
  show toZ8 (derivFam (P.bracket Q).S (P.bracket Q).nu (P.bracket Q).be z) =
    toZ8 (addZ (derivFam P.S P.nu P.be (derivFam Q.S Q.nu Q.be z))
      (negZ (derivFam Q.S Q.nu Q.be (derivFam P.S P.nu P.be z))))
  rw [toZ8_add, toZ8_neg, toZ8_derivFam (P.bracket Q).S, toZ8_derivFam P.S, toZ8_derivFam Q.S,
    toZ8_derivFam Q.S, toZ8_derivFam P.S, mat_bracket, cx_bracket_a, cx_bracket_b, cx_bracket_c,
    cl_bracket_a, cl_bracket_b, cl_bracket_c, ← traceless_eq P.hS, ← traceless_eq Q.hS]
  exact eqZ_of_check (valPQ (toZ8 z) (mat P.S) (cx P.nu t3a) (cx P.nu t3b) (cx P.nu t3c) (cl P.be t3a)
    (cl P.be t3b) (cl P.be t3c) (cx Q.nu t3a) (cx Q.nu t3b) (cx Q.nu t3c) (cl Q.be t3a) (cl Q.be t3b)
    (cl Q.be t3c) (mat Q.S) 𝟘) cC_bracket

/-- Parameters are determined by their derivation. -/
theorem DerParam.der_inj {P Q : DerParam} (h : P.der = Q.der) : P = Q := by
  obtain ⟨h1, h2, h3⟩ := derivFam_injective h
  exact DerParam.ext' h1 h2 h3

/-! ### The parameter bracket is a Lie bracket over `QStar` -/

theorem DerParam.bracket_jacobi (P Q R : DerParam) :
    (((P.bracket Q).bracket R).add ((Q.bracket R).bracket P)).add ((R.bracket P).bracket Q) = DerParam.zero := by
  apply DerParam.der_inj
  rw [DerParam.der_add, DerParam.der_add, DerParam.der_bracket, DerParam.der_bracket, DerParam.der_bracket,
    DerParam.der_bracket, DerParam.der_bracket, DerParam.der_bracket, DerParam.der_zero]
  exact commD_jacobi P.der_linear Q.der_linear R.der_linear

theorem DerParam.bracket_antisymm (P Q : DerParam) : Q.bracket P = (P.bracket Q).neg := by
  apply DerParam.der_inj
  rw [DerParam.der_bracket, DerParam.der_neg, DerParam.der_bracket]
  exact commD_antisymm _ _

theorem DerParam.bracket_self (P : DerParam) : P.bracket P = DerParam.zero := by
  apply DerParam.der_inj
  rw [DerParam.der_bracket, DerParam.der_zero]
  exact commD_self _

theorem DerParam.bracket_add_left (P P' Q : DerParam) :
    (P.add P').bracket Q = (P.bracket Q).add (P'.bracket Q) := by
  apply DerParam.der_inj
  rw [DerParam.der_bracket, DerParam.der_add, DerParam.der_add, DerParam.der_bracket, DerParam.der_bracket]
  exact commD_add_left _ _ _ Q.der_linear.map_add

theorem DerParam.bracket_add_right (P Q Q' : DerParam) :
    P.bracket (Q.add Q') = (P.bracket Q).add (P.bracket Q') := by
  apply DerParam.der_inj
  rw [DerParam.der_bracket, DerParam.der_add, DerParam.der_add, DerParam.der_bracket, DerParam.der_bracket]
  exact commD_add_right _ _ _ P.der_linear.map_add

theorem DerParam.bracket_smul_left (c : QStar) (P Q : DerParam) :
    (P.smul c).bracket Q = (P.bracket Q).smul c := by
  apply DerParam.der_inj
  rw [DerParam.der_bracket, DerParam.der_smul, DerParam.der_smul, DerParam.der_bracket]
  exact commD_smul_left c _ _ Q.der_linear.map_smul

theorem DerParam.bracket_smul_right (c : QStar) (P Q : DerParam) :
    P.bracket (Q.smul c) = (P.bracket Q).smul c := by
  apply DerParam.der_inj
  rw [DerParam.der_bracket, DerParam.der_smul, DerParam.der_smul, DerParam.der_bracket]
  exact commD_smul_right c _ _ P.der_linear.map_smul

/-! ### The carrier of linear derivations as a Lie algebra, and the equivalence -/

def LinDer.add (D E : LinDer) : LinDer := ⟨addDer D.1 E.1, linearDerivation_add D.2 E.2⟩
def LinDer.neg (D : LinDer) : LinDer := ⟨negDer D.1, linearDerivation_neg D.2⟩
def LinDer.smul (c : QStar) (D : LinDer) : LinDer := ⟨smulDer c D.1, linearDerivation_smul c D.2⟩
def LinDer.zero : LinDer := ⟨zeroDer, linearDerivation_zero⟩
/-- The operator commutator on linear derivations. -/
def LinDer.bracket (D E : LinDer) : LinDer := ⟨commD D.1 E.1, linearDerivation_commD D.2 E.2⟩

theorem toLinDer_add (P Q : DerParam) : toLinDer (P.add Q) = (toLinDer P).add (toLinDer Q) :=
  LinDer.ext' (DerParam.der_add P Q)
theorem toLinDer_neg (P : DerParam) : toLinDer P.neg = (toLinDer P).neg := LinDer.ext' (DerParam.der_neg P)
theorem toLinDer_smul (c : QStar) (P : DerParam) : toLinDer (P.smul c) = (toLinDer P).smul c :=
  LinDer.ext' (DerParam.der_smul c P)
theorem toLinDer_zero : toLinDer DerParam.zero = LinDer.zero := LinDer.ext' DerParam.der_zero
/-- `derivFam` is a Lie homomorphism onto the operator commutator. -/
theorem toLinDer_bracket (P Q : DerParam) : toLinDer (P.bracket Q) = (toLinDer P).bracket (toLinDer Q) :=
  LinDer.ext' (DerParam.der_bracket P Q)

theorem toLinDer_inj {P Q : DerParam} (h : toLinDer P = toLinDer Q) : P = Q := by
  rw [← paramsOf_toLinDer P, h, paramsOf_toLinDer]

theorem paramsOf_add (D E : LinDer) : paramsOf (D.add E) = (paramsOf D).add (paramsOf E) := by
  apply toLinDer_inj
  rw [toLinDer_paramsOf, toLinDer_add, toLinDer_paramsOf, toLinDer_paramsOf]
theorem paramsOf_smul (c : QStar) (D : LinDer) : paramsOf (D.smul c) = (paramsOf D).smul c := by
  apply toLinDer_inj
  rw [toLinDer_paramsOf, toLinDer_smul, toLinDer_paramsOf]
theorem paramsOf_bracket (D E : LinDer) : paramsOf (D.bracket E) = (paramsOf D).bracket (paramsOf E) := by
  apply toLinDer_inj
  rw [toLinDer_paramsOf, toLinDer_bracket, toLinDer_paramsOf, toLinDer_paramsOf]

/-! ### Fourteen independent coordinates -/

/-- Fourteen `QStar`-coordinates: eight matrix entries (`m₃₃ = −(m₁₁ + m₂₂)` is not a coordinate),
three coordinates of `ν ∈ T`, three dual coordinates of `β ∈ T*`. -/
structure C14 where
  m11 : QStar
  m12 : QStar
  m13 : QStar
  m21 : QStar
  m22 : QStar
  m23 : QStar
  m31 : QStar
  m32 : QStar
  n1 : QStar
  n2 : QStar
  n3 : QStar
  b1 : QStar
  b2 : QStar
  b3 : QStar

def C14.add (c d : C14) : C14 :=
  ⟨c.m11 + d.m11, c.m12 + d.m12, c.m13 + d.m13, c.m21 + d.m21, c.m22 + d.m22, c.m23 + d.m23,
   c.m31 + d.m31, c.m32 + d.m32, c.n1 + d.n1, c.n2 + d.n2, c.n3 + d.n3, c.b1 + d.b1, c.b2 + d.b2, c.b3 + d.b3⟩

def C14.smul (k : QStar) (c : C14) : C14 :=
  ⟨k * c.m11, k * c.m12, k * c.m13, k * c.m21, k * c.m22, k * c.m23, k * c.m31, k * c.m32,
   k * c.n1, k * c.n2, k * c.n3, k * c.b1, k * c.b2, k * c.b3⟩

/-- The linear operator on `T` with matrix `M` (in the basis `fT`). -/
def linOfMat (M : M3 QStar) : LinT where
  fn := fun x => mkT (mv1 M (cx x t3a) (cx x t3b) (cx x t3c)) (mv2 M (cx x t3a) (cx x t3b) (cx x t3c))
    (mv3 M (cx x t3a) (cx x t3b) (cx x t3c))
  map_add := fun x y => TT_ext_cx
    (by
      show _ = cx (mkT _ _ _) t3a + cx (mkT _ _ _) t3a
      rw [cx_mkT_a, cx_mkT_a, cx_mkT_a]
      exact polyCheck_sound (lookup (mToL M ++ [cx x t3a, cx x t3b, cx x t3c, cx y t3a, cx y t3b, cx y t3c]))
        (show polyCheck (mv1 (symM []) (PE.var i9 + PE.var i12) (PE.var i10 + PE.var i13) (PE.var i11 + PE.var i14))
          (mv1 (symM []) (PE.var i9) (PE.var i10) (PE.var i11) + mv1 (symM []) (PE.var i12) (PE.var i13) (PE.var i14))
          = true by decide +kernel))
    (by
      show _ = cx (mkT _ _ _) t3b + cx (mkT _ _ _) t3b
      rw [cx_mkT_b, cx_mkT_b, cx_mkT_b]
      exact polyCheck_sound (lookup (mToL M ++ [cx x t3a, cx x t3b, cx x t3c, cx y t3a, cx y t3b, cx y t3c]))
        (show polyCheck (mv2 (symM []) (PE.var i9 + PE.var i12) (PE.var i10 + PE.var i13) (PE.var i11 + PE.var i14))
          (mv2 (symM []) (PE.var i9) (PE.var i10) (PE.var i11) + mv2 (symM []) (PE.var i12) (PE.var i13) (PE.var i14))
          = true by decide +kernel))
    (by
      show _ = cx (mkT _ _ _) t3c + cx (mkT _ _ _) t3c
      rw [cx_mkT_c, cx_mkT_c, cx_mkT_c]
      exact polyCheck_sound (lookup (mToL M ++ [cx x t3a, cx x t3b, cx x t3c, cx y t3a, cx y t3b, cx y t3c]))
        (show polyCheck (mv3 (symM []) (PE.var i9 + PE.var i12) (PE.var i10 + PE.var i13) (PE.var i11 + PE.var i14))
          (mv3 (symM []) (PE.var i9) (PE.var i10) (PE.var i11) + mv3 (symM []) (PE.var i12) (PE.var i13) (PE.var i14))
          = true by decide +kernel))
  map_smul := fun c x => TT_ext_cx
    (by
      show _ = c * cx (mkT _ _ _) t3a
      rw [cx_mkT_a, cx_mkT_a]
      exact polyCheck_sound (lookup (mToL M ++ [cx x t3a, cx x t3b, cx x t3c, c]))
        (show polyCheck (mv1 (symM []) (PE.var i12 * PE.var i9) (PE.var i12 * PE.var i10) (PE.var i12 * PE.var i11))
          (PE.var i12 * mv1 (symM []) (PE.var i9) (PE.var i10) (PE.var i11)) = true by decide +kernel))
    (by
      show _ = c * cx (mkT _ _ _) t3b
      rw [cx_mkT_b, cx_mkT_b]
      exact polyCheck_sound (lookup (mToL M ++ [cx x t3a, cx x t3b, cx x t3c, c]))
        (show polyCheck (mv2 (symM []) (PE.var i12 * PE.var i9) (PE.var i12 * PE.var i10) (PE.var i12 * PE.var i11))
          (PE.var i12 * mv2 (symM []) (PE.var i9) (PE.var i10) (PE.var i11)) = true by decide +kernel))
    (by
      show _ = c * cx (mkT _ _ _) t3c
      rw [cx_mkT_c, cx_mkT_c]
      exact polyCheck_sound (lookup (mToL M ++ [cx x t3a, cx x t3b, cx x t3c, c]))
        (show polyCheck (mv3 (symM []) (PE.var i12 * PE.var i9) (PE.var i12 * PE.var i10) (PE.var i12 * PE.var i11))
          (PE.var i12 * mv3 (symM []) (PE.var i9) (PE.var i10) (PE.var i11)) = true by decide +kernel))

theorem cC_mvunit : checkM ⟨mv1 (symM []) PE.one PE.zero PE.zero, mv1 (symM []) PE.zero PE.one PE.zero,
    mv1 (symM []) PE.zero PE.zero PE.one, mv2 (symM []) PE.one PE.zero PE.zero, mv2 (symM []) PE.zero PE.one PE.zero,
    mv2 (symM []) PE.zero PE.zero PE.one, mv3 (symM []) PE.one PE.zero PE.zero, mv3 (symM []) PE.zero PE.one PE.zero,
    mv3 (symM []) PE.zero PE.zero PE.one⟩ (symM []) = true := by decide +kernel

/-- The matrix of `linOfMat M` is `M`. -/
theorem mat_linOfMat (M : M3 QStar) : mat (linOfMat M) = M := by
  have e := eqM_of_check (lookup (mToL M)) cC_mvunit
  apply m3_ext
  · show cx (mkT _ _ _) t3a = _
    rw [cx_mkT_a, cx_fT_aa, cx_fT_ab, cx_fT_ac]
    exact congrArg M3.m11 e
  · show cx (mkT _ _ _) t3a = _
    rw [cx_mkT_a, cx_fT_ba, cx_fT_bb, cx_fT_bc]
    exact congrArg M3.m12 e
  · show cx (mkT _ _ _) t3a = _
    rw [cx_mkT_a, cx_fT_ca, cx_fT_cb, cx_fT_cc]
    exact congrArg M3.m13 e
  · show cx (mkT _ _ _) t3b = _
    rw [cx_mkT_b, cx_fT_aa, cx_fT_ab, cx_fT_ac]
    exact congrArg M3.m21 e
  · show cx (mkT _ _ _) t3b = _
    rw [cx_mkT_b, cx_fT_ba, cx_fT_bb, cx_fT_bc]
    exact congrArg M3.m22 e
  · show cx (mkT _ _ _) t3b = _
    rw [cx_mkT_b, cx_fT_ca, cx_fT_cb, cx_fT_cc]
    exact congrArg M3.m23 e
  · show cx (mkT _ _ _) t3c = _
    rw [cx_mkT_c, cx_fT_aa, cx_fT_ab, cx_fT_ac]
    exact congrArg M3.m31 e
  · show cx (mkT _ _ _) t3c = _
    rw [cx_mkT_c, cx_fT_ba, cx_fT_bb, cx_fT_bc]
    exact congrArg M3.m32 e
  · show cx (mkT _ _ _) t3c = _
    rw [cx_mkT_c, cx_fT_ca, cx_fT_cb, cx_fT_cc]
    exact congrArg M3.m33 e

/-- The trace-zero matrix with the eight free entries of `c`. -/
def matOfC14 (c : C14) : M3 QStar := ⟨c.m11, c.m12, c.m13, c.m21, c.m22, c.m23, c.m31, c.m32, -(c.m11 + c.m22)⟩

theorem traceZero_ofC14 (c : C14) : TraceZero (linOfMat (matOfC14 c)) := by
  show tr3 (mat (linOfMat (matOfC14 c))) = 𝟘
  rw [mat_linOfMat]
  exact add_neg_cancel (c.m11 + c.m22)

/-- Coordinates of a parameter triple. -/
def toC14 (P : DerParam) : C14 :=
  ⟨(mat P.S).m11, (mat P.S).m12, (mat P.S).m13, (mat P.S).m21, (mat P.S).m22, (mat P.S).m23, (mat P.S).m31,
   (mat P.S).m32, cx P.nu t3a, cx P.nu t3b, cx P.nu t3c, cl P.be t3a, cl P.be t3b, cl P.be t3c⟩

/-- **Reconstruction** of a parameter triple from fourteen coordinates. -/
def ofC14 (c : C14) : DerParam :=
  ⟨linOfMat (matOfC14 c), traceZero_ofC14 c, mkT c.n1 c.n2 c.n3, mkD c.b1 c.b2 c.b3⟩

theorem toC14_ofC14 (c : C14) : toC14 (ofC14 c) = c := by
  show (⟨(mat (linOfMat (matOfC14 c))).m11, (mat (linOfMat (matOfC14 c))).m12, (mat (linOfMat (matOfC14 c))).m13,
    (mat (linOfMat (matOfC14 c))).m21, (mat (linOfMat (matOfC14 c))).m22, (mat (linOfMat (matOfC14 c))).m23,
    (mat (linOfMat (matOfC14 c))).m31, (mat (linOfMat (matOfC14 c))).m32,
    cx (mkT c.n1 c.n2 c.n3) t3a, cx (mkT c.n1 c.n2 c.n3) t3b, cx (mkT c.n1 c.n2 c.n3) t3c,
    cl (mkD c.b1 c.b2 c.b3) t3a, cl (mkD c.b1 c.b2 c.b3) t3b, cl (mkD c.b1 c.b2 c.b3) t3c⟩ : C14) = c
  rw [mat_linOfMat, cx_mkT_a, cx_mkT_b, cx_mkT_c, cl_mkD_a, cl_mkD_b, cl_mkD_c]
  rfl

theorem ofC14_toC14 (P : DerParam) : ofC14 (toC14 P) = P := by
  have h33 : -((mat P.S).m11 + (mat P.S).m22) = (mat P.S).m33 := by
    have h : (mat P.S).m11 + (mat P.S).m22 + (mat P.S).m33 = 𝟘 := P.hS
    rw [add_comm] at h
    exact (add_eq_zero_iff_eq_neg h).symm
  apply DerParam.ext'
  · apply LinT_ext_mat
    show mat (linOfMat (matOfC14 (toC14 P))) = mat P.S
    rw [mat_linOfMat]
    exact m3_ext rfl rfl rfl rfl rfl rfl rfl rfl h33
  · exact TT_ext_cx (cx_mkT_a _ _ _) (cx_mkT_b _ _ _) (cx_mkT_c _ _ _)
  · exact TD_ext_cl (cl_mkD_a _ _ _) (cl_mkD_b _ _ _) (cl_mkD_c _ _ _)

/-- The coordinate map is `QStar`-linear. -/
theorem toC14_add (P Q : DerParam) : toC14 (P.add Q) = (toC14 P).add (toC14 Q) := rfl
theorem toC14_smul (k : QStar) (P : DerParam) : toC14 (P.smul k) = (toC14 P).smul k := rfl

/-- **Independence**: a parameter triple with all fourteen coordinates zero is zero. -/
theorem toC14_injective {P Q : DerParam} (h : toC14 P = toC14 Q) : P = Q := by
  rw [← ofC14_toC14 P, h, ofC14_toC14]

/-! ### Phase D summary -/

/-- **Classification of the `QStar`-linear derivations of the oriented Zorn product.**
The maps `toLinDer` (`derivFam`) and `paramsOf` are mutually inverse between the parameter carrier
`{S : LinT // TraceZero S} × TT × TD` and the carrier `LinDer` of all linear derivations; both are
`QStar`-linear, and `toLinDer` carries the explicit parameter bracket to the operator commutator.
The parameter carrier is in turn in two-sided linear bijection with fourteen free coordinates. -/
theorem linDer_classification :
    (∀ D : LinDer, toLinDer (paramsOf D) = D) ∧ (∀ P : DerParam, paramsOf (toLinDer P) = P) ∧
    (∀ P Q : DerParam, toLinDer (P.add Q) = (toLinDer P).add (toLinDer Q)) ∧
    (∀ (c : QStar) (P : DerParam), toLinDer (P.smul c) = (toLinDer P).smul c) ∧
    (∀ P Q : DerParam, toLinDer (P.bracket Q) = (toLinDer P).bracket (toLinDer Q)) ∧
    (∀ c : C14, toC14 (ofC14 c) = c) ∧ (∀ P : DerParam, ofC14 (toC14 P) = P) :=
  ⟨toLinDer_paramsOf, paramsOf_toLinDer, toLinDer_add, toLinDer_smul, toLinDer_bracket, toC14_ofC14,
   ofC14_toC14⟩

end Zorn
end LocalStar
end
