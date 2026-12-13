module

public import LocalStar.ComplexObstruction
public import LocalStar.ZornCoord

@[expose] public section

/-!
# The intrinsic eight-dimensional carrier `Z₄ = L ⊕ T ⊕ T* ⊕ L*` (Task 14, Part II)

**Carrier.**  At arity `b = four` the center-relative child carrier is `CV four` (the Foundation
child-coordinate module over `QStar`).  Its transverse space is

`T = {x : CV four | ChildModule.InS x}` (`TT`, a subtype — the same `InS` as everywhere else),

with the Foundation transverse basis `tv · three j = e_{j+1} − e₀` (`fT j`, `j : Child three`,
`transverse_basis`).  The algebraic dual `T* = Hom_QStar(T, QStar)` is the type `TD` of
additive and homogeneous maps `T → QStar`; no identification of `T*` with `T` is used
(`flat_ne_coordDual`: the pairing-induced map `x ↦ dot x ·` differs from the dual-basis
identification).  The two scalar slots are the longitudinal line `L` (identified with `QStar`
by `c ↦ c · u`, `inL_iff_scalar`) and its dual `L*`.

`Z4 = QStar ⊕ T ⊕ T* ⊕ QStar` (`Z4`, elements `(a, x, α, d)`).

**Coordinates.**  `cx x j = x(shift j)` are the coordinates of `x ∈ T` in the basis `fT`
(Foundation `tv_span`), `cl α j = α(fT j)` those of `α ∈ T*` in the dual basis; `toZ8` /
`ofZ8` are mutually inverse linear maps `Z4 ≃ Z8 QStar` (`toZ8_ofZ8`, `ofZ8_toZ8`, `toZ8_add`,
`toZ8_smul`): **dimension eight**, with the explicit basis `zBasis` (`zBasis_indep`,
`zBasis_span`).

**Norm.**  `N(a, x, α, d) = a d − α(x)` (`normZ`, actual dual evaluation) equals the coordinate
norm (`normZ_coord`); it is a split (isotropic, indefinite) quadratic form: homogeneous of degree
two, with the polarisation `B` (`normZ_add`), nondegenerate (`polZ_nondegenerate`), and with
nonzero isotropic vectors (`normZ_isotropic`) and values `±1` (`normZ_indefinite`).
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

/-! ## Preconditions on `QStar` (Part I, §2) -/

theorem one_ne_neg_one' : (𝟙 : QStar) ≠ -𝟙 := fun e => two_ne_zero' (by
  have h : 𝟙 + 𝟙 = -𝟙 + (𝟙 : QStar) := by rw [← e]
  rw [neg_add_cancel] at h
  exact h)

/-- The field facts used by Task 14, all from the existing Foundation interface: `QStar` is
nontrivial, has inverses of nonzero elements, and the scalars `2 = 1 + 1` and `4 = natCast four`
are nonzero (characteristic zero).  The product itself divides by nothing; only the
longitudinal action (`ZornSkewAction`) uses `inv (natCast four)`. -/
theorem qstar_preconditions :
    (𝟘 : QStar) ≠ 𝟙 ∧ (∀ a : QStar, a ≠ 𝟘 → a * inv a = 𝟙) ∧ (𝟙 + 𝟙 : QStar) ≠ 𝟘 ∧
    natCast (K := QStar) four ≠ 𝟘 ∧ (𝟙 : QStar) ≠ -𝟙 :=
  ⟨zero_ne_one, fun a h => mul_inv_cancel a h, two_ne_zero',
   natCast_ne_zero_of_pos (TreeN.zero_lt_succ three), one_ne_neg_one'⟩

/-! ## The transverse space `T` -/

/-- `T = {x : CV four | Σ x = 0}`. -/
abbrev TT : Type := {x : CV four // InS x}

def addT (x y : TT) : TT := ⟨addV x.1 y.1, inS_addV x.2 y.2⟩
def smulT (c : QStar) (x : TT) : TT := ⟨smul c x.1, inS_smul c x.2⟩
def negT (x : TT) : TT :=
  ⟨negV x.1, by
    have h : coordSum x.1 = 𝟘 := x.2
    show coordSum (negV x.1) = 𝟘
    rw [coordSum_negV, h, neg_zero]⟩
def zeroT : TT := ⟨zeroV, inS_zero⟩

theorem TT_ext {x y : TT} (h : ∀ i, x.1 i = y.1 i) : x = y := Subtype.ext (funext h)

/-- Coordinates in the Foundation transverse basis: `cx x j = x(j + 1)`. -/
def cx (x : TT) (j : Child three) : QStar := x.1 (Child.shift UnitChild.only j)

/-- The Foundation transverse basis `e_{j+1} − e₀` of `T`. -/
def fT (j : Child three) : TT := ⟨tv UnitChild.only three j, tv_inS UnitChild.only three j⟩

theorem cx_fT (j k : Child three) : cx (fT j) k = delta k 𝟙 j := tv_at_shift j k

theorem d3 {a c : Child three} (h : c ≠ a) : delta (K := QStar) a 𝟙 c = 𝟘 := delta_ne _ h

theorem cx_fT_aa : cx (fT t3a) t3a = 𝟙 := by rw [cx_fT, delta_self]
theorem cx_fT_bb : cx (fT t3b) t3b = 𝟙 := by rw [cx_fT, delta_self]
theorem cx_fT_cc : cx (fT t3c) t3c = 𝟙 := by rw [cx_fT, delta_self]
theorem cx_fT_ab : cx (fT t3a) t3b = 𝟘 := by rw [cx_fT]; exact d3 (by decide)
theorem cx_fT_ac : cx (fT t3a) t3c = 𝟘 := by rw [cx_fT]; exact d3 (by decide)
theorem cx_fT_ba : cx (fT t3b) t3a = 𝟘 := by rw [cx_fT]; exact d3 (by decide)
theorem cx_fT_bc : cx (fT t3b) t3c = 𝟘 := by rw [cx_fT]; exact d3 (by decide)
theorem cx_fT_ca : cx (fT t3c) t3a = 𝟘 := by rw [cx_fT]; exact d3 (by decide)
theorem cx_fT_cb : cx (fT t3c) t3b = 𝟘 := by rw [cx_fT]; exact d3 (by decide)

/-- Linear combination of the basis. -/
def mkT (c1 c2 c3 : QStar) : TT := addT (addT (smulT c1 (fT t3a)) (smulT c2 (fT t3b))) (smulT c3 (fT t3c))

/-- **Spanning** (Foundation `tv_span`): `x = Σⱼ cx x j · fT j`. -/
theorem expandT (x : TT) : x = mkT (cx x t3a) (cx x t3b) (cx x t3c) := by
  apply TT_ext
  intro i
  have e := congrFun (tv_span x.1 x.2) i
  rw [e]
  show 𝟘 + _ + _ + _ = _
  rw [zero_add]
  rfl

theorem cx_mkT_a (c1 c2 c3 : QStar) : cx (mkT c1 c2 c3) t3a = c1 := by
  show c1 * cx (fT t3a) t3a + c2 * cx (fT t3b) t3a + c3 * cx (fT t3c) t3a = c1
  rw [cx_fT_aa, cx_fT_ba, cx_fT_ca, mul_one, mul_zero, mul_zero, add_zero, add_zero]

theorem cx_mkT_b (c1 c2 c3 : QStar) : cx (mkT c1 c2 c3) t3b = c2 := by
  show c1 * cx (fT t3a) t3b + c2 * cx (fT t3b) t3b + c3 * cx (fT t3c) t3b = c2
  rw [cx_fT_ab, cx_fT_bb, cx_fT_cb, mul_one, mul_zero, mul_zero, add_zero, zero_add]

theorem cx_mkT_c (c1 c2 c3 : QStar) : cx (mkT c1 c2 c3) t3c = c3 := by
  show c1 * cx (fT t3a) t3c + c2 * cx (fT t3b) t3c + c3 * cx (fT t3c) t3c = c3
  rw [cx_fT_ac, cx_fT_bc, cx_fT_cc, mul_one, mul_zero, mul_zero, zero_add, zero_add]

/-- Extensionality by coordinates (linear independence of the basis). -/
theorem TT_ext_cx {x y : TT} (ha : cx x t3a = cx y t3a) (hb : cx x t3b = cx y t3b)
    (hc : cx x t3c = cx y t3c) : x = y := by
  rw [expandT x, expandT y, ha, hb, hc]

/-! ## The algebraic dual `T* = Hom(T, QStar)` -/

/-- Linear functionals on `T`. -/
structure TD where
  fn : TT → QStar
  map_add : ∀ x y, fn (addT x y) = fn x + fn y
  map_smul : ∀ c x, fn (smulT c x) = c * fn x

theorem TD_ext {α β : TD} (h : ∀ x, α.fn x = β.fn x) : α = β := by
  cases α with
  | mk f _ _ =>
    cases β with
    | mk g _ _ =>
      have e : f = g := funext h
      subst e
      rfl

/-- Dual coordinates: `cl α j = α(fT j)`. -/
def cl (α : TD) (j : Child three) : QStar := α.fn (fT j)

/-- **Dual evaluation in coordinates**: `α(x) = Σⱼ cl α j · cx x j`. -/
theorem evalD (α : TD) (x : TT) :
    α.fn x = dot3 (cl α t3a) (cl α t3b) (cl α t3c) (cx x t3a) (cx x t3b) (cx x t3c) := by
  have e : α.fn x = α.fn (mkT (cx x t3a) (cx x t3b) (cx x t3c)) := congrArg α.fn (expandT x)
  rw [e]
  unfold mkT
  rw [α.map_add, α.map_add, α.map_smul, α.map_smul, α.map_smul]
  show _ = cl α t3a * cx x t3a + cl α t3b * cx x t3b + cl α t3c * cx x t3c
  rw [mul_comm (cl α t3a), mul_comm (cl α t3b), mul_comm (cl α t3c)]
  rfl

theorem TD_ext_cl {α β : TD} (ha : cl α t3a = cl β t3a) (hb : cl α t3b = cl β t3b)
    (hc : cl α t3c = cl β t3c) : α = β :=
  TD_ext fun x => by rw [evalD, evalD, ha, hb, hc]

/-- The functional with dual coordinates `(c₁, c₂, c₃)`. -/
def mkD (c1 c2 c3 : QStar) : TD where
  fn := fun x => dot3 c1 c2 c3 (cx x t3a) (cx x t3b) (cx x t3c)
  map_add := fun _ _ => dot3_add c1 c2 c3 _ _ _ _ _ _
  map_smul := fun c _ => dot3_smul c1 c2 c3 _ _ _ c

theorem cl_mkD_a (c1 c2 c3 : QStar) : cl (mkD c1 c2 c3) t3a = c1 := by
  show dot3 c1 c2 c3 (cx (fT t3a) t3a) (cx (fT t3a) t3b) (cx (fT t3a) t3c) = c1
  rw [cx_fT_aa, cx_fT_ab, cx_fT_ac]
  exact dot3_e1 c1 c2 c3

theorem cl_mkD_b (c1 c2 c3 : QStar) : cl (mkD c1 c2 c3) t3b = c2 := by
  show dot3 c1 c2 c3 (cx (fT t3b) t3a) (cx (fT t3b) t3b) (cx (fT t3b) t3c) = c2
  rw [cx_fT_ba, cx_fT_bb, cx_fT_bc]
  exact dot3_e2 c1 c2 c3

theorem cl_mkD_c (c1 c2 c3 : QStar) : cl (mkD c1 c2 c3) t3c = c3 := by
  show dot3 c1 c2 c3 (cx (fT t3c) t3a) (cx (fT t3c) t3b) (cx (fT t3c) t3c) = c3
  rw [cx_fT_ca, cx_fT_cb, cx_fT_cc]
  exact dot3_e3 c1 c2 c3

def addD (α β : TD) : TD where
  fn := fun x => α.fn x + β.fn x
  map_add := fun x y => by rw [α.map_add, β.map_add, add_add_add_comm]
  map_smul := fun c x => by rw [α.map_smul, β.map_smul, left_distrib]

def smulD (c : QStar) (α : TD) : TD where
  fn := fun x => c * α.fn x
  map_add := fun x y => by rw [α.map_add, left_distrib]
  map_smul := fun c' x => by rw [α.map_smul, mul_left_comm]

def negD (α : TD) : TD where
  fn := fun x => -α.fn x
  map_add := fun x y => by rw [α.map_add, neg_add]
  map_smul := fun c x => by rw [α.map_smul, mul_neg]

def zeroD : TD where
  fn := fun _ => 𝟘
  map_add := fun _ _ => (add_zero _).symm
  map_smul := fun _ _ => (mul_zero _).symm

/-- The dual basis `fT* j`: `fD j (fT k) = δⱼₖ`. -/
def fDa : TD := mkD 𝟙 𝟘 𝟘
def fDb : TD := mkD 𝟘 𝟙 𝟘
def fDc : TD := mkD 𝟘 𝟘 𝟙

/-! ## `T` and `T*` are different carriers -/

/-- The pairing-induced map `T → T*`, `x ↦ dot x ·` (an available identification, not used by
the product). -/
def flat (x : TT) : TD where
  fn := fun y => dot x.1 y.1
  map_add := fun y y' => by
    show sumC four (fun i => x.1 i * (y.1 i + y'.1 i)) = _
    rw [sumC_congr (fun i => left_distrib (x.1 i) (y.1 i) (y'.1 i)), sumC_add]
    rfl
  map_smul := fun c y => by
    show sumC four (fun i => x.1 i * (c * y.1 i)) = c * sumC four (fun i => x.1 i * y.1 i)
    rw [← sumC_mul_left]
    exact sumC_congr fun i => mul_left_comm _ _ _

/-- **The two natural identifications of `T` with `T*` differ**: the dot-pairing image of the
basis vector `fT t3a = e₁ − e₀` is not the dual-basis functional `fT* t3a` (they differ on
`fT t3b`, `dot(e₁ − e₀, e₂ − e₀) = 1`).  Hence `T*` is kept as a separate carrier. -/
theorem flat_ne_coordDual : flat (fT t3a) ≠ fDa := by
  intro h
  have e : (flat (fT t3a)).fn (fT t3b) = fDa.fn (fT t3b) := by rw [h]
  have e2 : fDa.fn (fT t3b) = 𝟘 := cl_mkD_b 𝟙 𝟘 𝟘
  have e1 : (flat (fT t3a)).fn (fT t3b) = 𝟙 := by
    show dot (tv UnitChild.only three t3a) (tv UnitChild.only three t3b) = 𝟙
    change (𝟘 : QStar) +
        tv (K := QStar) UnitChild.only three t3a q1 * tv UnitChild.only three t3b q1 +
        tv (K := QStar) UnitChild.only three t3a q2 * tv UnitChild.only three t3b q2 +
        tv (K := QStar) UnitChild.only three t3a q3 * tv UnitChild.only three t3b q3 +
        tv (K := QStar) UnitChild.only three t3a q4 * tv UnitChild.only three t3b q4 = 𝟙
    have ha0 : tv (K := QStar) UnitChild.only three t3a q1 = -𝟙 := tv_at_zero t3a
    have hb0 : tv (K := QStar) UnitChild.only three t3b q1 = -𝟙 := tv_at_zero t3b
    have ha2 : tv (K := QStar) UnitChild.only three t3a q2 = 𝟙 := cx_fT_aa
    have hb2 : tv (K := QStar) UnitChild.only three t3b q2 = 𝟘 := cx_fT_ba
    have ha3 : tv (K := QStar) UnitChild.only three t3a q3 = 𝟘 := cx_fT_ab
    have ha4 : tv (K := QStar) UnitChild.only three t3a q4 = 𝟘 := cx_fT_ac
    rw [ha0, hb0, ha2, hb2, ha3, ha4, zero_mul, zero_mul, mul_zero, add_zero, add_zero, add_zero,
      zero_add, neg_mul_neg, one_mul]
  rw [e1, e2] at e
  exact one_ne_zero' e

/-! ## The longitudinal line `L` and the identification with the scalar slot -/

/-- `L = span(u)` is identified with `QStar` by `c ↦ c · u` (bijective onto `InL`, and
injective because `u ≠ 0`). -/
theorem inL_iff_scalar (x : CV four) : InL x ↔ ∃ c : QStar, x = smul c (u QStar four) := Iff.rfl

theorem scalar_inj {c c' : QStar} (h : smul c (u QStar four) = smul c' (u QStar four)) : c = c' := by
  have e := congrFun h q1
  have e' : c * 𝟙 = c' * 𝟙 := e
  rw [mul_one, mul_one] at e'
  exact e'

/-! ## The carrier `Z4` -/

/-- `Z₄ = L ⊕ T ⊕ T* ⊕ L*`, elements `(a, x, α, d)`. -/
structure Z4 where
  a : QStar
  x : TT
  al : TD
  d : QStar

def addZ (z w : Z4) : Z4 := ⟨z.a + w.a, addT z.x w.x, addD z.al w.al, z.d + w.d⟩
def smulZ (c : QStar) (z : Z4) : Z4 := ⟨c * z.a, smulT c z.x, smulD c z.al, c * z.d⟩
def negZ (z : Z4) : Z4 := ⟨-z.a, negT z.x, negD z.al, -z.d⟩
def zeroZ : Z4 := ⟨𝟘, zeroT, zeroD, 𝟘⟩

/-- Coordinates. -/
def toZ8 (z : Z4) : Z8 QStar :=
  ⟨z.a, cx z.x t3a, cx z.x t3b, cx z.x t3c, cl z.al t3a, cl z.al t3b, cl z.al t3c, z.d⟩

/-- Element with given coordinates. -/
def ofZ8 (u : Z8 QStar) : Z4 := ⟨u.a, mkT u.x1 u.x2 u.x3, mkD u.l1 u.l2 u.l3, u.d⟩

theorem toZ8_ofZ8 (u : Z8 QStar) : toZ8 (ofZ8 u) = u := by
  cases u
  exact z8_ext rfl (cx_mkT_a _ _ _) (cx_mkT_b _ _ _) (cx_mkT_c _ _ _) (cl_mkD_a _ _ _)
    (cl_mkD_b _ _ _) (cl_mkD_c _ _ _) rfl

/-- `Z4` equality is coordinate equality. -/
theorem Z4_ext {z w : Z4} (h : toZ8 z = toZ8 w) : z = w := by
  have ha : z.a = w.a := congrArg Z8.a h
  have h1 : cx z.x t3a = cx w.x t3a := congrArg Z8.x1 h
  have h2 : cx z.x t3b = cx w.x t3b := congrArg Z8.x2 h
  have h3 : cx z.x t3c = cx w.x t3c := congrArg Z8.x3 h
  have h4 : cl z.al t3a = cl w.al t3a := congrArg Z8.l1 h
  have h5 : cl z.al t3b = cl w.al t3b := congrArg Z8.l2 h
  have h6 : cl z.al t3c = cl w.al t3c := congrArg Z8.l3 h
  have hd : z.d = w.d := congrArg Z8.d h
  have ex : z.x = w.x := TT_ext_cx h1 h2 h3
  have el : z.al = w.al := TD_ext_cl h4 h5 h6
  cases z
  cases w
  cases ha; cases ex; cases el; cases hd
  rfl

theorem ofZ8_toZ8 (z : Z4) : ofZ8 (toZ8 z) = z := Z4_ext (toZ8_ofZ8 (toZ8 z))

theorem toZ8_injective {z w : Z4} (h : toZ8 z = toZ8 w) : z = w := Z4_ext h

theorem toZ8_add (z w : Z4) : toZ8 (addZ z w) = addG (toZ8 z) (toZ8 w) := rfl
theorem toZ8_smul (c : QStar) (z : Z4) : toZ8 (smulZ c z) = smulG c (toZ8 z) := rfl
theorem toZ8_neg (z : Z4) : toZ8 (negZ z) = negG (toZ8 z) := rfl
theorem toZ8_zero : toZ8 zeroZ = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := rfl

/-! ## Dimension eight -/

/-- The explicit basis `(E_L, fT a, fT b, fT c, fT* a, fT* b, fT* c, E_{L*})`, arranged as a
coordinate tuple of elements of `Z4`. -/
def zBasis : Z8 Z4 :=
  ⟨⟨𝟙, zeroT, zeroD, 𝟘⟩, ⟨𝟘, fT t3a, zeroD, 𝟘⟩, ⟨𝟘, fT t3b, zeroD, 𝟘⟩, ⟨𝟘, fT t3c, zeroD, 𝟘⟩,
   ⟨𝟘, zeroT, fDa, 𝟘⟩, ⟨𝟘, zeroT, fDb, 𝟘⟩, ⟨𝟘, zeroT, fDc, 𝟘⟩, ⟨𝟘, zeroT, zeroD, 𝟙⟩⟩

/-- The linear combination `Σ cₖ Bₖ` of a tuple of elements. -/
def lin8 (c : Z8 QStar) (B : Z8 Z4) : Z4 :=
  addZ (addZ (addZ (addZ (addZ (addZ (addZ (smulZ c.a B.a) (smulZ c.x1 B.x1)) (smulZ c.x2 B.x2))
    (smulZ c.x3 B.x3)) (smulZ c.l1 B.l1)) (smulZ c.l2 B.l2)) (smulZ c.l3 B.l3)) (smulZ c.d B.d)

/-- The coordinate tuples of the basis are the unit tuples. -/
theorem toZ8_zBasis : (⟨toZ8 zBasis.a, toZ8 zBasis.x1, toZ8 zBasis.x2, toZ8 zBasis.x3, toZ8 zBasis.l1,
    toZ8 zBasis.l2, toZ8 zBasis.l3, toZ8 zBasis.d⟩ : Z8 (Z8 QStar)) = eK := by
  have h1 : toZ8 zBasis.x1 = ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := by
    show (⟨𝟘, cx (fT t3a) t3a, cx (fT t3a) t3b, cx (fT t3a) t3c, 𝟘, 𝟘, 𝟘, 𝟘⟩ : Z8 QStar) = _
    rw [cx_fT_aa, cx_fT_ab, cx_fT_ac]
  have h2 : toZ8 zBasis.x2 = ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := by
    show (⟨𝟘, cx (fT t3b) t3a, cx (fT t3b) t3b, cx (fT t3b) t3c, 𝟘, 𝟘, 𝟘, 𝟘⟩ : Z8 QStar) = _
    rw [cx_fT_ba, cx_fT_bb, cx_fT_bc]
  have h3 : toZ8 zBasis.x3 = ⟨𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩ := by
    show (⟨𝟘, cx (fT t3c) t3a, cx (fT t3c) t3b, cx (fT t3c) t3c, 𝟘, 𝟘, 𝟘, 𝟘⟩ : Z8 QStar) = _
    rw [cx_fT_ca, cx_fT_cb, cx_fT_cc]
  have h4 : toZ8 zBasis.l1 = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘⟩ := by
    show (⟨𝟘, 𝟘, 𝟘, 𝟘, cl fDa t3a, cl fDa t3b, cl fDa t3c, 𝟘⟩ : Z8 QStar) = _
    rw [fDa, cl_mkD_a, cl_mkD_b, cl_mkD_c]
  have h5 : toZ8 zBasis.l2 = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘⟩ := by
    show (⟨𝟘, 𝟘, 𝟘, 𝟘, cl fDb t3a, cl fDb t3b, cl fDb t3c, 𝟘⟩ : Z8 QStar) = _
    rw [fDb, cl_mkD_a, cl_mkD_b, cl_mkD_c]
  have h6 : toZ8 zBasis.l3 = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘⟩ := by
    show (⟨𝟘, 𝟘, 𝟘, 𝟘, cl fDc t3a, cl fDc t3b, cl fDc t3c, 𝟘⟩ : Z8 QStar) = _
    rw [fDc, cl_mkD_a, cl_mkD_b, cl_mkD_c]
  rw [h1, h2, h3, h4, h5, h6]
  rfl

/-- **Linear independence**: the coordinates of a combination of the basis are its
coefficients. -/
theorem zBasis_coord (c : Z8 QStar) : toZ8 (lin8 c zBasis) = c := by
  have e : toZ8 (lin8 c zBasis) = lin8G c ⟨toZ8 zBasis.a, toZ8 zBasis.x1, toZ8 zBasis.x2,
    toZ8 zBasis.x3, toZ8 zBasis.l1, toZ8 zBasis.l2, toZ8 zBasis.l3, toZ8 zBasis.d⟩ := rfl
  rw [e, toZ8_zBasis, lin8G_eK]

theorem lin8_zBasis (c : Z8 QStar) : lin8 c zBasis = ofZ8 c := by
  apply Z4_ext
  rw [toZ8_ofZ8, zBasis_coord]

/-- **Spanning**: every element is the combination of `zBasis` with its coordinates. -/
theorem zBasis_span (z : Z4) : z = lin8 (toZ8 z) zBasis := by
  rw [lin8_zBasis, ofZ8_toZ8]

theorem zBasis_indep (c : Z8 QStar) (h : lin8 c zBasis = zeroZ) :
    c = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := by
  rw [← zBasis_coord c, h]
  rfl

/-! ## The split quadratic norm -/

/-- `N(a, x, α, d) = a d − α(x)` (actual dual evaluation). -/
def normZ (z : Z4) : QStar := z.a * z.d + -z.al.fn z.x

/-- The polarisation `B(z, w) = a e + c d − α(y) − β(x)`. -/
def polZ (z w : Z4) : QStar := z.a * w.d + w.a * z.d + -z.al.fn w.x + -w.al.fn z.x

theorem normZ_coord (z : Z4) : normZ z = normG (toZ8 z) := by
  unfold normZ
  rw [evalD]
  rfl

theorem polZ_coord (z w : Z4) : polZ z w = polG (toZ8 z) (toZ8 w) := by
  unfold polZ
  rw [evalD, evalD]
  rfl

/-- Homogeneity of degree two: `N(c z) = c² N(z)`. -/
theorem normZ_smul (c : QStar) (z : Z4) : normZ (smulZ c z) = c * c * normZ z := by
  rw [normZ_coord, normZ_coord, toZ8_smul, normG_smul]

/-- Polarisation: `N(z + w) = N(z) + N(w) + B(z, w)`. -/
theorem normZ_add (z w : Z4) : normZ (addZ z w) = normZ z + normZ w + polZ z w := by
  rw [normZ_coord, normZ_coord, normZ_coord, polZ_coord, toZ8_add, normG_add]

theorem polZ_symm (z w : Z4) : polZ z w = polZ w z := by
  unfold polZ
  rw [add_comm (z.a * w.d), add_assoc, add_assoc, add_comm (-z.al.fn w.x), ← add_assoc, ← add_assoc]

/-- `B(z, z) = 2 N(z)`. -/
theorem polZ_self (z : Z4) : polZ z z = (𝟙 + 𝟙) * normZ z := by
  unfold polZ normZ
  rw [two_mul', add_assoc (z.a * z.d) (z.a * z.d), add_add_add_comm, ← add_assoc, ← add_assoc]

/-- The basis vectors used to test nondegeneracy. -/
def eL : Z4 := ⟨𝟙, zeroT, zeroD, 𝟘⟩
def eLs : Z4 := ⟨𝟘, zeroT, zeroD, 𝟙⟩

/-- **Nondegeneracy of the polarisation**: if `B(z, w) = 0` for every `w`, then `z = 0`. -/
theorem polZ_nondegenerate (z : Z4) (h : ∀ w, polZ z w = 𝟘) : z = zeroZ := by
  have hG : ∀ w : Z8 QStar, polG (toZ8 z) w = 𝟘 := fun w => by
    rw [← toZ8_ofZ8 w, ← polZ_coord]
    exact h _
  have neg0 : ∀ {t : QStar}, -t = 𝟘 → t = 𝟘 := fun {t} e => by rw [← neg_neg t, e, neg_zero]
  apply Z4_ext
  apply z8_ext
  · rw [← polG_e_d]; exact hG _
  · exact neg0 (by rw [← polG_e_l1]; exact hG _)
  · exact neg0 (by rw [← polG_e_l2]; exact hG _)
  · exact neg0 (by rw [← polG_e_l3]; exact hG _)
  · exact neg0 (by rw [← polG_e_x1]; exact hG _)
  · exact neg0 (by rw [← polG_e_x2]; exact hG _)
  · exact neg0 (by rw [← polG_e_x3]; exact hG _)
  · rw [← polG_e_a]; exact hG _

/-- **Isotropy**: `E_L = (1, 0, 0, 0) ≠ 0` has `N = 0`. -/
theorem normZ_isotropic : eL ≠ zeroZ ∧ normZ eL = 𝟘 := by
  refine ⟨fun h => one_ne_zero' (congrArg Z4.a h), ?_⟩
  show 𝟙 * 𝟘 + -(𝟘 : QStar) = 𝟘
  rw [mul_zero, neg_zero, add_zero]

/-- **Indefiniteness** (split form): `N` takes both values `1` and `−1`. -/
theorem normZ_indefinite : normZ (addZ eL eLs) = 𝟙 ∧ normZ (ofZ8 ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘⟩) = -𝟙 := by
  constructor
  · show (𝟙 + 𝟘) * (𝟘 + 𝟙) + -(𝟘 + 𝟘 : QStar) = 𝟙
    rw [add_zero, zero_add, mul_one, add_zero, neg_zero, add_zero]
  · rw [normZ_coord, toZ8_ofZ8]
    show 𝟘 * 𝟘 + -(𝟙 * 𝟙 + 𝟘 * 𝟘 + 𝟘 * 𝟘 : QStar) = -𝟙
    rw [mul_zero, mul_one, add_zero, add_zero, zero_add]

end Zorn
end LocalStar
end
