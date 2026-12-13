module

public import LocalStar.ZornProperties
public import LocalStar.HistoryDuality

@[expose] public section

/-!
# Historical skew operators and actions on `Z₄` (Task 14, Part VII, §18–§20)

**Transverse operators.**  A `QStar`-linear map `S : T → T` (`LinT`) has a matrix `mat S` in the
transverse basis `fT` (`cx_apply`) and a trace `trT S`.  It acts on `T*` *contragrediently*
(`precD S α = α ∘ S`; no identification of `T*` with `T` is used) and on `Z₄` by
`D_S(a, x, α, d) = (0, S x, −α ∘ S, 0)` (`derivZ`, coordinates `toZ8_derivZ`).

* **Derivation criterion** (`derivZ_iff`, CLOSED for all linear `S`):
  `D_S` is a derivation of the oriented Zorn product **iff** `tr S = 0`.  (`⇐`: kernel
  certificate `derivG_of_trace_zero`; `⇒`: the defect of `D_S` on `(X₁, X₂)` is `−tr S`,
  `c_defect`.)
* **Skew ⇒ trace zero** (`trace_zero_of_skew`): if `S` is skew for the coordinate pairing on `T`
  (`⟨Sx, y⟩ = −⟨x, Sy⟩`), then `8 · tr S = 0` (explicit identity in the Gram entries,
  `c_skew_trace`), and `8 ≠ 0` in `QStar`.
* **Response commutators** (`ttT`, `ttT_derivation`): for every skew `M : COp four` (in particular
  every compressed response commutator, e.g. the historical `J_{ij}` = `histJ i j`) the transverse
  block `S = ttS M` restricted to `T` is linear and skew, hence `D_S` is a derivation.

**Longitudinal components.**
* Every derivation kills the unit (`derivation_one`), so for an additive derivation the
  `T`-components of `D(e_L)` and `D(e_{L*})` are opposite (`derivation_L_coupling`).
* **Obstruction** (`longitudinal_obstruction`): no additive derivation sends `e_L` to a nonzero
  transverse vector while leaving `L*` uncoupled from `T`.  The explicit block extension
  `blockZ M` of a skew `M` (its `L ⊕ T` block is exactly `M`, `blockZ_extends_T`,
  `blockZ_extends_L`; on `L* ⊕ T*` it acts contragrediently) is therefore **not** a derivation
  whenever its coupling `a = ltA M` is nonzero (`blockZ_not_derivation`); this holds for every
  mandatory historical commutator (`hist_blockZ_not_derivation`).
* **Conditional positive result**: for every `ν ∈ T` and `β ∈ T*` the maps
  `D_ν(a,x,α,d) = (α(ν), (d−a)ν, −ν×x, −α(ν))` and
  `D'_β(a,x,α,d) = (−β(x), β×α, (a−d)β, β(x))` are derivations (`derivNu_derivation`,
  `derivBe_derivation`), and sums of derivations are derivations (`derivation_add`).  A
  longitudinal coupling `a` can thus be realised by a derivation only after the *additional choice*
  of coupling `L*` by `−a` (`derivNu_L_coupling`); this choice is not supplied by the response
  operator itself.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Linear operators on `T` and their matrices -/

/-- `QStar`-linear endomorphisms of `T`. -/
structure LinT where
  fn : TT → TT
  map_add : ∀ x y, fn (addT x y) = addT (fn x) (fn y)
  map_smul : ∀ c x, fn (smulT c x) = smulT c (fn x)

/-- The matrix of `S` in the transverse basis: `mᵢⱼ = cx (S (fT j)) i`. -/
def mat (S : LinT) : M3 QStar :=
  ⟨cx (S.fn (fT t3a)) t3a, cx (S.fn (fT t3b)) t3a, cx (S.fn (fT t3c)) t3a,
   cx (S.fn (fT t3a)) t3b, cx (S.fn (fT t3b)) t3b, cx (S.fn (fT t3c)) t3b,
   cx (S.fn (fT t3a)) t3c, cx (S.fn (fT t3b)) t3c, cx (S.fn (fT t3c)) t3c⟩

/-- The trace of `S` (in the transverse basis). -/
def trT (S : LinT) : QStar := tr3 (mat S)

theorem cx_apply (S : LinT) (x : TT) (j : Child three) :
    cx (S.fn x) j = cx x t3a * cx (S.fn (fT t3a)) j + cx x t3b * cx (S.fn (fT t3b)) j +
      cx x t3c * cx (S.fn (fT t3c)) j := by
  have e : S.fn x = S.fn (mkT (cx x t3a) (cx x t3b) (cx x t3c)) := congrArg S.fn (expandT x)
  rw [e]
  unfold mkT
  rw [S.map_add, S.map_add, S.map_smul, S.map_smul, S.map_smul]
  rfl

/-- The contragredient action on `T*`: `α ↦ α ∘ S`. -/
def precD (S : LinT) (α : TD) : TD where
  fn := fun y => α.fn (S.fn y)
  map_add := fun y y' => by rw [S.map_add, α.map_add]
  map_smul := fun c y => by rw [S.map_smul, α.map_smul]

/-- `D_S(a, x, α, d) = (0, S x, −α ∘ S, 0)`. -/
def derivZ (S : LinT) (z : Z4) : Z4 := ⟨𝟘, S.fn z.x, negD (precD S z.al), 𝟘⟩

theorem toZ8_derivZ (S : LinT) (z : Z4) : toZ8 (derivZ S z) = derivG 𝟘 (mat S) (toZ8 z) := by
  apply z8_ext
  · rfl
  · show cx (S.fn z.x) t3a = _
    rw [cx_apply, mul_comm (cx z.x t3a), mul_comm (cx z.x t3b), mul_comm (cx z.x t3c)]
    rfl
  · show cx (S.fn z.x) t3b = _
    rw [cx_apply, mul_comm (cx z.x t3a), mul_comm (cx z.x t3b), mul_comm (cx z.x t3c)]
    rfl
  · show cx (S.fn z.x) t3c = _
    rw [cx_apply, mul_comm (cx z.x t3a), mul_comm (cx z.x t3b), mul_comm (cx z.x t3c)]
    rfl
  · show -(z.al.fn (S.fn (fT t3a))) = _
    rw [evalD]
    rfl
  · show -(z.al.fn (S.fn (fT t3b))) = _
    rw [evalD]
    rfl
  · show -(z.al.fn (S.fn (fT t3c))) = _
    rw [evalD]
    rfl
  · rfl

/-- Derivations of the oriented Zorn product. -/
def IsDerivation (D : Z4 → Z4) : Prop := ∀ z w, D (zmul z w) = addZ (zmul (D z) w) (zmul z (D w))

theorem derivZ_of_trace_zero {S : LinT} (h : trT S = 𝟘) : IsDerivation (derivZ S) := fun z w =>
  Z4_ext (by
    rw [toZ8_derivZ, toZ8_zmul, toZ8_add, toZ8_zmul, toZ8_zmul, toZ8_derivZ, toZ8_derivZ]
    exact derivG_of_trace_zero _ h _ _)

/-- Defect certificate: on `(X₁, X₂)` the `l₃`-component of `D(zw) − D(z)w − zD(w)` is `−tr`. -/
theorem c_defect : polyCheck (derivG PE.zero (symM []) (zmulG pX1 pX2)).l3
    ((addG (zmulG (derivG PE.zero (symM []) pX1) pX2) (zmulG pX1 (derivG PE.zero (symM []) pX2))).l3 +
      -tr3 (symM [])) = true := by decide +kernel

theorem trace_zero_of_derivation {S : LinT} (h : IsDerivation (derivZ S)) : trT S = 𝟘 := by
  have e := congrArg Z8.l3 (congrArg toZ8 (h X1 X2))
  rw [toZ8_derivZ, toZ8_add, toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_derivZ, toZ8_derivZ, toZ8_X1,
    toZ8_X2] at e
  have c : (derivG 𝟘 (mat S) (zmulG ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩)).l3 =
      (addG (zmulG (derivG 𝟘 (mat S) ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩) ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩)
        (zmulG ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ (derivG 𝟘 (mat S) ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩))).l3 +
      -trT S :=
    polyCheck_sound (lookup (mToL (mat S))) c_defect
  rw [e] at c
  have c2 : -trT S = 𝟘 := (add_left_cancel (c.symm.trans (add_zero _).symm))
  exact neg_eq_zero' c2

/-- **Derivation criterion**: `D_S` is a derivation iff `tr S = 0`. -/
theorem derivZ_iff (S : LinT) : IsDerivation (derivZ S) ↔ trT S = 𝟘 :=
  ⟨trace_zero_of_derivation, derivZ_of_trace_zero⟩

/-! ## Skew operators have trace zero -/

theorem q1_val (x : TT) : x.1 q1 = -(cx x t3a + cx x t3b + cx x t3c) := by
  have h : 𝟘 + x.1 q1 + cx x t3a + cx x t3b + cx x t3c = 𝟘 := x.2
  have e : 𝟘 + x.1 q1 + cx x t3a + cx x t3b + cx x t3c = x.1 q1 + (cx x t3a + cx x t3b + cx x t3c) :=
    polyCheck_sound (lookup [x.1 q1, cx x t3a, cx x t3b, cx x t3c])
      (show polyCheck (PE.zero + vv i0 + vv i1 + vv i2 + vv i3) (vv i0 + (vv i1 + vv i2 + vv i3)) = true
        by decide +kernel)
  rw [e] at h
  exact add_eq_zero_iff_eq_neg h

/-- The coordinate pairing on `T`: `⟨x, y⟩ = (Σx)(Σy) + Σ xⱼ yⱼ` (Gram matrix `I + J`). -/
theorem dotT (x y : TT) : dot x.1 y.1 = (cx x t3a + cx x t3b + cx x t3c) * (cx y t3a + cx y t3b + cx y t3c) +
    dot3 (cx x t3a) (cx x t3b) (cx x t3c) (cx y t3a) (cx y t3b) (cx y t3c) := by
  rw [dot4, q1_val x, q1_val y]
  exact polyCheck_sound (lookup [cx x t3a, cx x t3b, cx x t3c, cx y t3a, cx y t3b, cx y t3c])
    (show polyCheck (PE.zero + -(vv i0 + vv i1 + vv i2) * -(vv i3 + vv i4 + vv i5) + vv i0 * vv i3 +
        vv i1 * vv i4 + vv i2 * vv i5)
      ((vv i0 + vv i1 + vv i2) * (vv i3 + vv i4 + vv i5) + dot3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5))
      = true by decide +kernel)

theorem dot_fT (i : Child three) (y : TT) :
    dot (fT i).1 y.1 = (cx y t3a + cx y t3b + cx y t3c) + cx y i := by
  rw [dotT]
  rcases three_cases i with rfl | rfl | rfl
  · rw [cx_fT_aa, cx_fT_ab, cx_fT_ac, dot3_e1', add_zero, add_zero, one_mul]
  · rw [cx_fT_ba, cx_fT_bb, cx_fT_bc, dot3_e2', add_zero, zero_add, one_mul]
  · rw [cx_fT_ca, cx_fT_cb, cx_fT_cc, dot3_e3', zero_add, zero_add, one_mul]

/-- Skewness for the coordinate pairing on `T`. -/
def SkewT (S : LinT) : Prop := ∀ x y : TT, dot (S.fn x).1 y.1 = -dot x.1 (S.fn y).1

/-- Entry `E(cᵢ, cⱼ, mⱼᵢ, mᵢⱼ) = (cᵢ + mⱼᵢ) + (cⱼ + mᵢⱼ)` of `G M + Mᵀ G` (`G = I + J`). -/
def eE {α : Type} [Add α] (ci cj mji mij : α) : α := (ci + mji) + (cj + mij)

def cs1 {α : Type} [Add α] (M : M3 α) : α := M.m11 + M.m21 + M.m31
def cs2 {α : Type} [Add α] (M : M3 α) : α := M.m12 + M.m22 + M.m32
def cs3 {α : Type} [Add α] (M : M3 α) : α := M.m13 + M.m23 + M.m33

/-- `4 Σᵢ Eᵢᵢ − Σᵢⱼ Eᵢⱼ` (which equals `8 tr M`). -/
def esum {α : Type} [Add α] [Mul α] [Neg α] (o : α) (M : M3 α) : α :=
  (o + o + o + o) * (eE (cs1 M) (cs1 M) M.m11 M.m11 + eE (cs2 M) (cs2 M) M.m22 M.m22 +
    eE (cs3 M) (cs3 M) M.m33 M.m33) +
  -(eE (cs1 M) (cs1 M) M.m11 M.m11 + eE (cs1 M) (cs2 M) M.m21 M.m12 + eE (cs1 M) (cs3 M) M.m31 M.m13 +
    eE (cs2 M) (cs1 M) M.m12 M.m21 + eE (cs2 M) (cs2 M) M.m22 M.m22 + eE (cs2 M) (cs3 M) M.m32 M.m23 +
    eE (cs3 M) (cs1 M) M.m13 M.m31 + eE (cs3 M) (cs2 M) M.m23 M.m32 + eE (cs3 M) (cs3 M) M.m33 M.m33)

theorem c_skew_trace : polyCheck ((PE.one + PE.one) * ((PE.one + PE.one) * (PE.one + PE.one)) * tr3 (symM []))
    (esum PE.one (symM [])) = true := by decide +kernel

theorem eE_zero {S : LinT} (hS : SkewT S) (i j : Child three) :
    eE (cx (S.fn (fT i)) t3a + cx (S.fn (fT i)) t3b + cx (S.fn (fT i)) t3c)
      (cx (S.fn (fT j)) t3a + cx (S.fn (fT j)) t3b + cx (S.fn (fT j)) t3c)
      (cx (S.fn (fT i)) j) (cx (S.fn (fT j)) i) = 𝟘 := by
  have h := hS (fT i) (fT j)
  rw [dot_comm, dot_fT, dot_fT] at h
  unfold eE
  rw [h]
  exact neg_add_cancel _

theorem eight_ne_zero : ((𝟙 : QStar) + 𝟙) * ((𝟙 + 𝟙) * (𝟙 + 𝟙)) ≠ 𝟘 :=
  mul_ne_zero' two_ne_zero' (mul_ne_zero' two_ne_zero' two_ne_zero')

/-- **Skew transverse operators have trace zero.** -/
theorem trace_zero_of_skew {S : LinT} (hS : SkewT S) : trT S = 𝟘 := by
  have c : ((𝟙 : QStar) + 𝟙) * ((𝟙 + 𝟙) * (𝟙 + 𝟙)) * trT S = esum 𝟙 (mat S) :=
    polyCheck_sound (lookup (mToL (mat S))) c_skew_trace
  have h11 : eE (cs1 (mat S)) (cs1 (mat S)) (mat S).m11 (mat S).m11 = 𝟘 := eE_zero hS t3a t3a
  have h12 : eE (cs1 (mat S)) (cs2 (mat S)) (mat S).m21 (mat S).m12 = 𝟘 := eE_zero hS t3a t3b
  have h13 : eE (cs1 (mat S)) (cs3 (mat S)) (mat S).m31 (mat S).m13 = 𝟘 := eE_zero hS t3a t3c
  have h21 : eE (cs2 (mat S)) (cs1 (mat S)) (mat S).m12 (mat S).m21 = 𝟘 := eE_zero hS t3b t3a
  have h22 : eE (cs2 (mat S)) (cs2 (mat S)) (mat S).m22 (mat S).m22 = 𝟘 := eE_zero hS t3b t3b
  have h23 : eE (cs2 (mat S)) (cs3 (mat S)) (mat S).m32 (mat S).m23 = 𝟘 := eE_zero hS t3b t3c
  have h31 : eE (cs3 (mat S)) (cs1 (mat S)) (mat S).m13 (mat S).m31 = 𝟘 := eE_zero hS t3c t3a
  have h32 : eE (cs3 (mat S)) (cs2 (mat S)) (mat S).m23 (mat S).m32 = 𝟘 := eE_zero hS t3c t3b
  have h33 : eE (cs3 (mat S)) (cs3 (mat S)) (mat S).m33 (mat S).m33 = 𝟘 := eE_zero hS t3c t3c
  unfold esum at c
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33] at c
  repeat rw [add_zero] at c
  rw [mul_zero, neg_zero, add_zero] at c
  exact eq_zero_of_mul_eq_zero_left eight_ne_zero c

/-! ## Transverse blocks of skew child operators (response commutators) -/

theorem lt04' : TreeN.PathLT TreeN.zero four := TreeN.zero_lt_succ three

theorem cact_addV (M : COp four) (x y : CV four) : cact M (addV x y) = addV (cact M x) (cact M y) :=
  funext fun i => cact_add M x y i

theorem cact_smulV (M : COp four) (c : QStar) (x : CV four) : cact M (smul c x) = smul c (cact M x) :=
  funext fun i => cact_smul M c x i

/-- The transverse block `S = ttS M` as a linear operator on `T`. -/
def ttT (M : COp four) : LinT where
  fn := fun x => ⟨ttS M x.1, projS_inS lt04' _⟩
  map_add := fun x y => Subtype.ext (by
    show projS (cact M (projS (addV x.1 y.1))) = addV (projS (cact M (projS x.1))) (projS (cact M (projS y.1)))
    rw [projS_addV, cact_addV, projS_addV])
  map_smul := fun c x => Subtype.ext (by
    show projS (cact M (projS (smul c x.1))) = smul c (projS (cact M (projS x.1)))
    rw [projS_smul, cact_smulV, projS_smul])

theorem ttT_skew {M : COp four} (hM : IsSkewC M) : SkewT (ttT M) := fun x y => by
  show dot (ttS M x.1) y.1 = -dot x.1 (ttS M y.1)
  have e := ttS_skew lt04' hM x.1 y.1
  rw [projS_of_inS lt04' y.2, projS_of_inS lt04' x.2] at e
  rw [dot_comm, e]

/-- **Transverse blocks of skew operators act by derivations** on `Z₄`. -/
theorem ttT_derivation {M : COp four} (hM : IsSkewC M) : IsDerivation (derivZ (ttT M)) :=
  derivZ_of_trace_zero (trace_zero_of_skew (ttT_skew hM))

theorem histJ_skew (i j : Child four) : IsSkewC (histJ i j) :=
  comp_skew (comm_respR_respR_skew _ _)

/-- **Historical commutators**: the transverse block of every mandatory historical commutator
`J_{ij}` acts on `Z₄` by a derivation. -/
theorem hist_ttT_derivation (i j : Child four) : IsDerivation (derivZ (ttT (histJ i j))) :=
  ttT_derivation (histJ_skew i j)

/-! ## Longitudinal components -/

/-- **Every derivation kills the unit.** -/
theorem derivation_one {D : Z4 → Z4} (hD : IsDerivation D) : D oneZ = zeroZ := by
  have e := hD oneZ oneZ
  rw [zmul_one_left, zmul_one_right, zmul_one_left] at e
  exact toZ8_addZ_self e

theorem one_eq_eL_add : oneZ = addZ eL eLs :=
  Z4_ext (z8_ext (add_zero 𝟙).symm (add_zero 𝟘).symm (add_zero 𝟘).symm (add_zero 𝟘).symm
    (add_zero 𝟘).symm (add_zero 𝟘).symm (add_zero 𝟘).symm (zero_add 𝟙).symm)

/-- For an additive derivation the transverse parts of `D(e_L)` and `D(e_{L*})` cancel. -/
theorem derivation_L_coupling {D : Z4 → Z4} (hD : IsDerivation D)
    (hadd : ∀ z w, D (addZ z w) = addZ (D z) (D w)) : addT (D eL).x (D eLs).x = zeroT := by
  have e := derivation_one hD
  rw [one_eq_eL_add, hadd] at e
  exact congrArg Z4.x e

theorem addT_zero_right (x : TT) : addT x zeroT = x := TT_ext fun i => add_zero (x.1 i)

/-- **Longitudinal obstruction**: an additive derivation cannot couple `L` into `T` by a nonzero
vector while leaving `L*` uncoupled from `T`. -/
theorem longitudinal_obstruction {D : Z4 → Z4} (hadd : ∀ z w, D (addZ z w) = addZ (D z) (D w))
    {ν : TT} (hL : (D eL).x = ν) (hLs : (D eLs).x = zeroT) (hν : ν ≠ zeroT) : ¬ IsDerivation D := by
  intro hD
  have e := derivation_L_coupling hD hadd
  rw [hL, hLs, addT_zero_right] at e
  exact hν e

/-- The coupling vector `a = ltA M ∈ T` of a skew `M`. -/
def ltT {M : COp four} (hM : IsSkewC M) : TT := ⟨ltA M, ltA_inS hM⟩

/-- The functional `x ↦ −¼ ⟨a, x⟩` (the `T → L` block of `M`). -/
def betaM {M : COp four} (hM : IsSkewC M) : TD :=
  smulD (-inv (natCast four)) (flat (ltT hM))

/-- **The block extension of a skew `M` to `Z₄`**: on `L ⊕ T` (with `L ≅ QStar` by `s ↦ s u`) it is
`M = [[0, β], [a, S]]`; on `L* ⊕ T*` it is the contragredient `−Mᵀ`:
`(a, x, α, d) ↦ (β(x), a·a_M + S x, −(d β + α ∘ S), −α(a_M))`. -/
def blockZ {M : COp four} (hM : IsSkewC M) (z : Z4) : Z4 :=
  ⟨(betaM hM).fn z.x, addT (smulT z.a (ltT hM)) ((ttT M).fn z.x),
   negD (addD (smulD z.d (betaM hM)) (precD (ttT M) z.al)), -(z.al.fn (ltT hM))⟩

/-- `blockZ` agrees with `M` on the longitudinal line: `M (s u) = s a`. -/
theorem blockZ_extends_L {M : COp four} (hM : IsSkewC M) (s : QStar) (i : Child four) :
    cact M (smul s ones) i = (blockZ hM ⟨s, zeroT, zeroD, 𝟘⟩).x.1 i + -(ttS M zeroV i) := by
  rw [cact_smul]
  show s * ltA M i = s * ltA M i + ttS M zeroV i + -(ttS M zeroV i)
  rw [add_assoc, add_neg_cancel, add_zero]

/-- `blockZ` agrees with `M` on `T`: `M y = β(y) u + S y` for `y ∈ T`. -/
theorem blockZ_extends_T {M : COp four} (hM : IsSkewC M) (y : TT) (i : Child four) :
    cact M y.1 i = (blockZ hM ⟨𝟘, y, zeroD, 𝟘⟩).a * ones i + (blockZ hM ⟨𝟘, y, zeroD, 𝟘⟩).x.1 i := by
  rw [lt_decomp hM y.1 i, projS_of_inS lt04' y.2]
  have hs : coordSum y.1 = 𝟘 := y.2
  rw [hs, mul_zero, zero_mul, zero_add]
  show -(inv (natCast four) * dot (ltA M) y.1) + ttS M y.1 i =
    -inv (natCast four) * dot (ltA M) y.1 * 𝟙 + (𝟘 * ltA M i + ttS M y.1 i)
  rw [mul_one, zero_mul, zero_add, neg_mul]

theorem blockZ_one {M : COp four} (hM : IsSkewC M) : (blockZ hM oneZ).x = ltT hM := by
  apply TT_ext
  intro i
  show 𝟙 * ltA M i + ttS M zeroV i = ltA M i
  have e : ttS M zeroV i = 𝟘 := by
    have h0 : (zeroV : CV four) = smul 𝟘 zeroV := funext fun _ => (zero_mul _).symm
    show projS (cact M (projS zeroV)) i = 𝟘
    rw [h0, projS_smul, cact_smulV, projS_smul]
    exact zero_mul _
  rw [e, add_zero, one_mul]

/-- **The block extension is not a derivation** whenever the coupling `a = ltA M` is nonzero. -/
theorem blockZ_not_derivation {M : COp four} (hM : IsSkewC M) {l : Child four} (hl : ltA M l ≠ 𝟘) :
    ¬ IsDerivation (blockZ hM) := by
  intro hD
  have e := congrArg Z4.x (derivation_one hD)
  rw [blockZ_one] at e
  exact hl (congrArg (fun t : TT => t.1 l) e)

/-- **Historical obstruction**: for every mandatory history `H_{ij}` (`i ≠ j`) the block extension
of its commutator `J_{ij}` is not a derivation (its longitudinal coupling is nonzero). -/
theorem hist_blockZ_not_derivation {i j : Child four} (hij : i ≠ j) :
    ¬ IsDerivation (blockZ (histJ_skew i j)) := by
  obtain ⟨l, hl⟩ := hist_ltA_nonzero hij
  exact blockZ_not_derivation (histJ_skew i j) hl

/-! ## The longitudinal derivations `D_ν`, `D'_β` (conditional realisation) -/

/-- `D_ν(a, x, α, d) = (α(ν), (d − a) ν, −ν × x, −α(ν))`. -/
def derivNu (ν : TT) (z : Z4) : Z4 :=
  ⟨z.al.fn ν, smulT (z.d + -z.a) ν, negD (crossTT ν z.x), -(z.al.fn ν)⟩

/-- `D'_β(a, x, α, d) = (−β(x), β × α, (a − d) β, β(x))`. -/
def derivBe (β : TD) (z : Z4) : Z4 :=
  ⟨-(β.fn z.x), crossDD β z.al, smulD (z.a + -z.d) β, β.fn z.x⟩

def dNuG {α : Type} [Add α] [Mul α] [Neg α] (n1 n2 n3 : α) (z : Z8 α) : Z8 α :=
  ⟨dot3 z.l1 z.l2 z.l3 n1 n2 n3, (z.d + -z.a) * n1, (z.d + -z.a) * n2, (z.d + -z.a) * n3,
   -crs n2 n3 z.x2 z.x3, -crs n3 n1 z.x3 z.x1, -crs n1 n2 z.x1 z.x2, -dot3 z.l1 z.l2 z.l3 n1 n2 n3⟩

def dBeG {α : Type} [Add α] [Mul α] [Neg α] (n1 n2 n3 : α) (z : Z8 α) : Z8 α :=
  ⟨-dot3 n1 n2 n3 z.x1 z.x2 z.x3, crs n2 n3 z.l2 z.l3, crs n3 n1 z.l3 z.l1, crs n1 n2 z.l1 z.l2,
   (z.a + -z.d) * n1, (z.a + -z.d) * n2, (z.a + -z.d) * n3, dot3 n1 n2 n3 z.x1 z.x2 z.x3⟩

def nP1 : PE := PE.var k16
def nP2 : PE := PE.var (vs k16)
def nP3 : PE := PE.var (vs (vs k16))

theorem c_dNu : checkZ (dNuG nP1 nP2 nP3 (zmulG sZ sW))
    (addG (zmulG (dNuG nP1 nP2 nP3 sZ) sW) (zmulG sZ (dNuG nP1 nP2 nP3 sW))) = true := by decide +kernel

theorem c_dBe : checkZ (dBeG nP1 nP2 nP3 (zmulG sZ sW))
    (addG (zmulG (dBeG nP1 nP2 nP3 sZ) sW) (zmulG sZ (dBeG nP1 nP2 nP3 sW))) = true := by decide +kernel

theorem toZ8_derivNu (ν : TT) (z : Z4) :
    toZ8 (derivNu ν z) = dNuG (cx ν t3a) (cx ν t3b) (cx ν t3c) (toZ8 z) := by
  apply z8_ext
  · show z.al.fn ν = _
    rw [evalD]
    rfl
  · rfl
  · rfl
  · rfl
  · show -cl (crossTT ν z.x) t3a = _
    rw [cl_crossTT_a]
    rfl
  · show -cl (crossTT ν z.x) t3b = _
    rw [cl_crossTT_b]
    rfl
  · show -cl (crossTT ν z.x) t3c = _
    rw [cl_crossTT_c]
    rfl
  · show -(z.al.fn ν) = _
    rw [evalD]
    rfl

theorem toZ8_derivBe (β : TD) (z : Z4) :
    toZ8 (derivBe β z) = dBeG (cl β t3a) (cl β t3b) (cl β t3c) (toZ8 z) := by
  apply z8_ext
  · show -(β.fn z.x) = _
    rw [evalD]
    rfl
  · show cx (crossDD β z.al) t3a = _
    unfold crossDD
    rw [cx_mkT_a]
    rfl
  · show cx (crossDD β z.al) t3b = _
    unfold crossDD
    rw [cx_mkT_b]
    rfl
  · show cx (crossDD β z.al) t3c = _
    unfold crossDD
    rw [cx_mkT_c]
    rfl
  · rfl
  · rfl
  · rfl
  · show β.fn z.x = _
    rw [evalD]
    rfl

/-- **`D_ν` is a derivation** for every `ν ∈ T`. -/
theorem derivNu_derivation (ν : TT) : IsDerivation (derivNu ν) := fun z w =>
  Z4_ext (by
    rw [toZ8_derivNu, toZ8_zmul, toZ8_add, toZ8_zmul, toZ8_zmul, toZ8_derivNu, toZ8_derivNu]
    exact eqZ_of_check (lookup (toL (toZ8 z) ++ (toL (toZ8 w) ++ [cx ν t3a, cx ν t3b, cx ν t3c]))) c_dNu)

/-- **`D'_β` is a derivation** for every `β ∈ T*`. -/
theorem derivBe_derivation (β : TD) : IsDerivation (derivBe β) := fun z w =>
  Z4_ext (by
    rw [toZ8_derivBe, toZ8_zmul, toZ8_add, toZ8_zmul, toZ8_zmul, toZ8_derivBe, toZ8_derivBe]
    exact eqZ_of_check (lookup (toL (toZ8 z) ++ (toL (toZ8 w) ++ [cl β t3a, cl β t3b, cl β t3c]))) c_dBe)

/-- `D_ν` couples `L` by `−ν` and `L*` by `+ν`. -/
theorem derivNu_L_coupling (ν : TT) :
    (derivNu ν eL).x = smulT (-𝟙) ν ∧ (derivNu ν eLs).x = smulT 𝟙 ν := by
  constructor
  · show smulT (𝟘 + -𝟙) ν = _
    rw [zero_add]
  · show smulT (𝟙 + -𝟘) ν = _
    rw [neg_zero, add_zero]

theorem addZ_swap4 (a b c d : Z4) : addZ (addZ a b) (addZ c d) = addZ (addZ a c) (addZ b d) :=
  Z4_ext (by
    rw [toZ8_add, toZ8_add, toZ8_add, toZ8_add, toZ8_add, toZ8_add]
    exact z8_ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)
      (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)
      (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _))

/-- Sums of derivations are derivations. -/
theorem derivation_add {D₁ D₂ : Z4 → Z4} (h₁ : IsDerivation D₁) (h₂ : IsDerivation D₂) :
    IsDerivation (fun z => addZ (D₁ z) (D₂ z)) := fun z w => by
  show addZ (D₁ (zmul z w)) (D₂ (zmul z w)) = addZ (zmul (addZ (D₁ z) (D₂ z)) w) (zmul z (addZ (D₁ w) (D₂ w)))
  rw [h₁, h₂, zmul_add_left, zmul_add_right, addZ_swap4 (zmul (D₁ z) w), addZ_swap4]

end Zorn
end LocalStar
end
