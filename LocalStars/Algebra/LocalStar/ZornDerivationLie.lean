module

public import LocalStar.ZornSkewAction

@[expose] public section

/-!
# Task 35, Phase D2–D3 — the Lie algebra of transverse endomorphisms and the Zorn derivations

**Carrier.**  `LinT` (the existing `QStar`-linear endomorphisms of `T`) with the pointwise operations
`addL`, `negL`, `smulL`, `zeroL`, composition `compL` and the commutator
`commL S U = S ∘ U − U ∘ S`.  Every identity is reduced to the existing matrix `mat` in the transverse
basis `fT` (`LinT_ext_mat`: a linear map is determined by its matrix; `mat_compL`: the matrix of a
composite is the matrix product `mmulG`), and then checked by `PolyId` certificates on symbolic
`3 × 3` matrices.

**D2.**
* `commL` is bilinear, alternating, antisymmetric and satisfies the Jacobi identity
  (`commL_add_left`, …, `commL_jacobi`);
* `trT (commL S U) = 0` for **all** `S, U` (`trT_commL`), `trT` is linear, hence the trace-zero
  endomorphisms are closed under `addL`, `negL`, `smulL`, `commL` (`traceZero_*`): a Lie subalgebra;
* `derivZ` is linear (`derivZ_addL`, `derivZ_smulL`) and **a Lie algebra homomorphism**
  `derivZ (commL S U) = derivZ S ∘ derivZ U − derivZ U ∘ derivZ S` (`derivZ_commL`), including the
  contragredient `T*`-component; it is **faithful** (`derivZ_injective`).  By the existing criterion
  `derivZ_iff` its restriction to trace-zero operators lands in the derivations of the oriented Zorn
  product; the commutator of two `derivZ` is always a derivation (`derivZ_comm_derivation`), even
  when the factors are not.

**D3.** For trace-zero `S`, the mixed commutators close (`comm_derivZ_derivNu`,
`comm_derivZ_derivBe`, `comm_derivNu_derivBe`, `comm_derivNu_derivNu`, `comm_derivBe_derivBe`) on the
`8 + 3 + 3` parameter family `derivZ S + derivNu ν + derivBe β`; the parameterisation is injective
(`derivFam_injective`).  See the individual statements for the exact formulas.  No identification
with `g₂` or any real form is made.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Generic `3 × 3` matrix operations -/

section MGen
variable {α : Type} [Add α] [Mul α] [Neg α]

def maddG (M N : M3 α) : M3 α :=
  ⟨M.m11 + N.m11, M.m12 + N.m12, M.m13 + N.m13, M.m21 + N.m21, M.m22 + N.m22, M.m23 + N.m23,
   M.m31 + N.m31, M.m32 + N.m32, M.m33 + N.m33⟩

def mnegG (M : M3 α) : M3 α :=
  ⟨-M.m11, -M.m12, -M.m13, -M.m21, -M.m22, -M.m23, -M.m31, -M.m32, -M.m33⟩

def msmulG (c : α) (M : M3 α) : M3 α :=
  ⟨c * M.m11, c * M.m12, c * M.m13, c * M.m21, c * M.m22, c * M.m23, c * M.m31, c * M.m32, c * M.m33⟩

/-- Matrix product `(M N)ᵢⱼ = Σₖ Mᵢₖ Nₖⱼ`. -/
def mmulG (M N : M3 α) : M3 α :=
  ⟨M.m11 * N.m11 + M.m12 * N.m21 + M.m13 * N.m31, M.m11 * N.m12 + M.m12 * N.m22 + M.m13 * N.m32,
   M.m11 * N.m13 + M.m12 * N.m23 + M.m13 * N.m33,
   M.m21 * N.m11 + M.m22 * N.m21 + M.m23 * N.m31, M.m21 * N.m12 + M.m22 * N.m22 + M.m23 * N.m32,
   M.m21 * N.m13 + M.m22 * N.m23 + M.m23 * N.m33,
   M.m31 * N.m11 + M.m32 * N.m21 + M.m33 * N.m31, M.m31 * N.m12 + M.m32 * N.m22 + M.m33 * N.m32,
   M.m31 * N.m13 + M.m32 * N.m23 + M.m33 * N.m33⟩

/-- Matrix commutator `M N − N M`. -/
def mcommG (M N : M3 α) : M3 α := maddG (mmulG M N) (mnegG (mmulG N M))

end MGen

/-- Entrywise certificate. -/
def checkM (M N : M3 PE) : Bool :=
  polyCheck M.m11 N.m11 && polyCheck M.m12 N.m12 && polyCheck M.m13 N.m13 &&
  polyCheck M.m21 N.m21 && polyCheck M.m22 N.m22 && polyCheck M.m23 N.m23 &&
  polyCheck M.m31 N.m31 && polyCheck M.m32 N.m32 && polyCheck M.m33 N.m33

section MTransfer
variable {K : Type} [CRing K]

def evM (ρ : TreeN → K) (M : M3 PE) : M3 K :=
  ⟨M.m11.eval ρ, M.m12.eval ρ, M.m13.eval ρ, M.m21.eval ρ, M.m22.eval ρ, M.m23.eval ρ,
   M.m31.eval ρ, M.m32.eval ρ, M.m33.eval ρ⟩

omit [CRing K] in
theorem m3_ext {M N : M3 K} (h11 : M.m11 = N.m11) (h12 : M.m12 = N.m12) (h13 : M.m13 = N.m13)
    (h21 : M.m21 = N.m21) (h22 : M.m22 = N.m22) (h23 : M.m23 = N.m23) (h31 : M.m31 = N.m31)
    (h32 : M.m32 = N.m32) (h33 : M.m33 = N.m33) : M = N := by
  cases M
  cases N
  cases h11; cases h12; cases h13; cases h21; cases h22; cases h23; cases h31; cases h32; cases h33
  rfl

theorem eqM_of_check (ρ : TreeN → K) {M N : M3 PE} (h : checkM M N = true) : evM ρ M = evM ρ N := by
  unfold checkM at h
  have e8 := Bool.and_eq_true_iff.mp h
  have e7 := Bool.and_eq_true_iff.mp e8.1
  have e6 := Bool.and_eq_true_iff.mp e7.1
  have e5 := Bool.and_eq_true_iff.mp e6.1
  have e4 := Bool.and_eq_true_iff.mp e5.1
  have e3 := Bool.and_eq_true_iff.mp e4.1
  have e2 := Bool.and_eq_true_iff.mp e3.1
  have e1 := Bool.and_eq_true_iff.mp e2.1
  exact m3_ext (polyCheck_sound ρ e1.1) (polyCheck_sound ρ e1.2) (polyCheck_sound ρ e2.2)
    (polyCheck_sound ρ e3.2) (polyCheck_sound ρ e4.2) (polyCheck_sound ρ e5.2) (polyCheck_sound ρ e6.2)
    (polyCheck_sound ρ e7.2) (polyCheck_sound ρ e8.2)

end MTransfer

/-! ### Symbolic matrices (variables `0..8`, `9..17`, `18..26`) and scalar `27` -/

def j9 : TreeN := i9
def j18 : TreeN := vs i17
def j27 : TreeN := vs (vs (vs k24))

def sMa : M3 PE := symM i0
def sMb : M3 PE := symM j9
def sMc : M3 PE := symM j18
def sCm : PE := PE.var j27

/-- The valuation of `sMa, sMb, sMc, sCm`. -/
def valM {K : Type} [CRing K] (A B C : M3 K) (c : K) : TreeN → K :=
  lookup (mToL A ++ (mToL B ++ (mToL C ++ [c])))

theorem c_comm_addL : checkM (mcommG (maddG sMa sMb) sMc) (maddG (mcommG sMa sMc) (mcommG sMb sMc)) = true := by
  decide +kernel
theorem c_comm_addR : checkM (mcommG sMa (maddG sMb sMc)) (maddG (mcommG sMa sMb) (mcommG sMa sMc)) = true := by
  decide +kernel
theorem c_comm_smulL : checkM (mcommG (msmulG sCm sMa) sMb) (msmulG sCm (mcommG sMa sMb)) = true := by
  decide +kernel
theorem c_comm_smulR : checkM (mcommG sMa (msmulG sCm sMb)) (msmulG sCm (mcommG sMa sMb)) = true := by
  decide +kernel
theorem c_comm_anti : checkM (mcommG sMb sMa) (mnegG (mcommG sMa sMb)) = true := by decide +kernel
theorem c_comm_self : checkM (mcommG sMa sMa)
    ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩ = true := by
  decide +kernel
theorem c_jacobiM : checkM (maddG (maddG (mcommG (mcommG sMa sMb) sMc) (mcommG (mcommG sMb sMc) sMa))
    (mcommG (mcommG sMc sMa) sMb))
    ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩ = true := by
  decide +kernel
theorem c_tr_comm : polyCheck (tr3 (mcommG sMa sMb)) PE.zero = true := by decide +kernel
theorem c_tr_add : polyCheck (tr3 (maddG sMa sMb)) (tr3 sMa + tr3 sMb) = true := by decide +kernel
theorem c_tr_neg : polyCheck (tr3 (mnegG sMa)) (-tr3 sMa) = true := by decide +kernel
theorem c_tr_smul : polyCheck (tr3 (msmulG sCm sMa)) (sCm * tr3 sMa) = true := by decide +kernel

/-! ## Operations on `LinT` -/

theorem LinT_ext {S U : LinT} (h : ∀ x, S.fn x = U.fn x) : S = U := by
  cases S with
  | mk f fa fs =>
    cases U with
    | mk g ga gs =>
      have e : f = g := funext h
      cases e
      rfl

/-- Composition `S ∘ U`. -/
def compL (S U : LinT) : LinT where
  fn := fun x => S.fn (U.fn x)
  map_add := fun x y => by rw [U.map_add, S.map_add]
  map_smul := fun c x => by rw [U.map_smul, S.map_smul]

def addL (S U : LinT) : LinT where
  fn := fun x => addT (S.fn x) (U.fn x)
  map_add := fun x y => by
    rw [S.map_add, U.map_add]
    exact TT_ext fun i => add_add_add_comm _ _ _ _
  map_smul := fun c x => by
    rw [S.map_smul, U.map_smul]
    exact TT_ext fun i => (left_distrib _ _ _).symm

def negL (S : LinT) : LinT where
  fn := fun x => negT (S.fn x)
  map_add := fun x y => by
    rw [S.map_add]
    exact TT_ext fun i => neg_add _ _
  map_smul := fun c x => by
    rw [S.map_smul]
    exact TT_ext fun i => (mul_neg _ _).symm

def smulL (c : QStar) (S : LinT) : LinT where
  fn := fun x => smulT c (S.fn x)
  map_add := fun x y => by
    rw [S.map_add]
    exact TT_ext fun i => left_distrib _ _ _
  map_smul := fun d x => by
    rw [S.map_smul]
    exact TT_ext fun i => mul_left_comm _ _ _

def zeroL : LinT where
  fn := fun _ => zeroT
  map_add := fun _ _ => TT_ext fun _ => (add_zero _).symm
  map_smul := fun c _ => TT_ext fun _ => (mul_zero c).symm

def idL : LinT where
  fn := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- **The commutator** `[S, U] = S ∘ U − U ∘ S`. -/
def commL (S U : LinT) : LinT := addL (compL S U) (negL (compL U S))

/-! ### Matrices of the operations -/

theorem mat_addL (S U : LinT) : mat (addL S U) = maddG (mat S) (mat U) := rfl
theorem mat_negL (S : LinT) : mat (negL S) = mnegG (mat S) := rfl
theorem mat_smulL (c : QStar) (S : LinT) : mat (smulL c S) = msmulG c (mat S) := rfl
theorem mat_zeroL : mat zeroL = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ := rfl

theorem cx_comp (S U : LinT) (j i : Child three) :
    cx (S.fn (U.fn (fT j))) i = cx (S.fn (fT t3a)) i * cx (U.fn (fT j)) t3a +
      cx (S.fn (fT t3b)) i * cx (U.fn (fT j)) t3b + cx (S.fn (fT t3c)) i * cx (U.fn (fT j)) t3c := by
  rw [cx_apply S (U.fn (fT j)) i, mul_comm (cx (U.fn (fT j)) t3a), mul_comm (cx (U.fn (fT j)) t3b),
    mul_comm (cx (U.fn (fT j)) t3c)]

/-- The matrix of a composite is the matrix product. -/
theorem mat_compL (S U : LinT) : mat (compL S U) = mmulG (mat S) (mat U) :=
  m3_ext (cx_comp S U _ _) (cx_comp S U _ _) (cx_comp S U _ _) (cx_comp S U _ _) (cx_comp S U _ _)
    (cx_comp S U _ _) (cx_comp S U _ _) (cx_comp S U _ _) (cx_comp S U _ _)

theorem mat_commL (S U : LinT) : mat (commL S U) = mcommG (mat S) (mat U) := by
  unfold commL
  rw [mat_addL, mat_negL, mat_compL, mat_compL]
  rfl

/-- **A linear map is determined by its matrix.** -/
theorem LinT_ext_mat {S U : LinT} (h : mat S = mat U) : S = U := by
  have h11 : cx (S.fn (fT t3a)) t3a = cx (U.fn (fT t3a)) t3a := congrArg M3.m11 h
  have h12 : cx (S.fn (fT t3b)) t3a = cx (U.fn (fT t3b)) t3a := congrArg M3.m12 h
  have h13 : cx (S.fn (fT t3c)) t3a = cx (U.fn (fT t3c)) t3a := congrArg M3.m13 h
  have h21 : cx (S.fn (fT t3a)) t3b = cx (U.fn (fT t3a)) t3b := congrArg M3.m21 h
  have h22 : cx (S.fn (fT t3b)) t3b = cx (U.fn (fT t3b)) t3b := congrArg M3.m22 h
  have h23 : cx (S.fn (fT t3c)) t3b = cx (U.fn (fT t3c)) t3b := congrArg M3.m23 h
  have h31 : cx (S.fn (fT t3a)) t3c = cx (U.fn (fT t3a)) t3c := congrArg M3.m31 h
  have h32 : cx (S.fn (fT t3b)) t3c = cx (U.fn (fT t3b)) t3c := congrArg M3.m32 h
  have h33 : cx (S.fn (fT t3c)) t3c = cx (U.fn (fT t3c)) t3c := congrArg M3.m33 h
  apply LinT_ext
  intro x
  apply TT_ext_cx
  · rw [cx_apply, cx_apply U, h11, h12, h13]
  · rw [cx_apply, cx_apply U, h21, h22, h23]
  · rw [cx_apply, cx_apply U, h31, h32, h33]

/-! ### The Lie algebra laws (D2) -/

theorem commL_add_left (S S' U : LinT) : commL (addL S S') U = addL (commL S U) (commL S' U) := by
  apply LinT_ext_mat
  rw [mat_commL, mat_addL, mat_addL, mat_commL, mat_commL]
  exact eqM_of_check (valM (mat S) (mat S') (mat U) 𝟘) c_comm_addL

theorem commL_add_right (S U U' : LinT) : commL S (addL U U') = addL (commL S U) (commL S U') := by
  apply LinT_ext_mat
  rw [mat_commL, mat_addL, mat_addL, mat_commL, mat_commL]
  exact eqM_of_check (valM (mat S) (mat U) (mat U') 𝟘) c_comm_addR

theorem commL_smul_left (c : QStar) (S U : LinT) : commL (smulL c S) U = smulL c (commL S U) := by
  apply LinT_ext_mat
  rw [mat_commL, mat_smulL, mat_smulL, mat_commL]
  exact eqM_of_check (valM (mat S) (mat U) (mat U) c) c_comm_smulL

theorem commL_smul_right (c : QStar) (S U : LinT) : commL S (smulL c U) = smulL c (commL S U) := by
  apply LinT_ext_mat
  rw [mat_commL, mat_smulL, mat_smulL, mat_commL]
  exact eqM_of_check (valM (mat S) (mat U) (mat U) c) c_comm_smulR

/-- Alternating. -/
theorem commL_self (S : LinT) : commL S S = zeroL := by
  apply LinT_ext_mat
  rw [mat_commL, mat_zeroL]
  exact eqM_of_check (valM (mat S) (mat S) (mat S) 𝟘) c_comm_self

/-- Antisymmetric. -/
theorem commL_antisymm (S U : LinT) : commL U S = negL (commL S U) := by
  apply LinT_ext_mat
  rw [mat_commL, mat_negL, mat_commL]
  exact eqM_of_check (valM (mat S) (mat U) (mat U) 𝟘) c_comm_anti

/-- **Jacobi identity** for the commutator of transverse endomorphisms. -/
theorem commL_jacobi (S U V : LinT) :
    addL (addL (commL (commL S U) V) (commL (commL U V) S)) (commL (commL V S) U) = zeroL := by
  apply LinT_ext_mat
  rw [mat_addL, mat_addL, mat_commL, mat_commL, mat_commL, mat_commL, mat_commL, mat_commL, mat_zeroL]
  exact eqM_of_check (valM (mat S) (mat U) (mat V) 𝟘) c_jacobiM

/-! ### Trace -/

theorem trT_commL (S U : LinT) : trT (commL S U) = 𝟘 := by
  unfold trT
  rw [mat_commL]
  exact polyCheck_sound (valM (mat S) (mat U) (mat U) 𝟘) c_tr_comm

theorem trT_addL (S U : LinT) : trT (addL S U) = trT S + trT U := by
  unfold trT
  rw [mat_addL]
  exact polyCheck_sound (valM (mat S) (mat U) (mat U) 𝟘) c_tr_add

theorem trT_negL (S : LinT) : trT (negL S) = -trT S := by
  unfold trT
  rw [mat_negL]
  exact polyCheck_sound (valM (mat S) (mat S) (mat S) 𝟘) c_tr_neg

theorem trT_smulL (c : QStar) (S : LinT) : trT (smulL c S) = c * trT S := by
  unfold trT
  rw [mat_smulL]
  exact polyCheck_sound (valM (mat S) (mat S) (mat S) c) c_tr_smul

theorem trT_zeroL : trT zeroL = 𝟘 := by
  show 𝟘 + 𝟘 + 𝟘 = 𝟘
  rw [add_zero, add_zero]

/-- The trace-zero endomorphisms `sl(T)`. -/
def TraceZero (S : LinT) : Prop := trT S = 𝟘

theorem traceZero_zero : TraceZero zeroL := trT_zeroL

theorem traceZero_add {S U : LinT} (hS : TraceZero S) (hU : TraceZero U) : TraceZero (addL S U) := by
  unfold TraceZero at *
  rw [trT_addL, hS, hU, add_zero]

theorem traceZero_neg {S : LinT} (hS : TraceZero S) : TraceZero (negL S) := by
  unfold TraceZero at *
  rw [trT_negL, hS, neg_zero]

theorem traceZero_smul (c : QStar) {S : LinT} (hS : TraceZero S) : TraceZero (smulL c S) := by
  unfold TraceZero at *
  rw [trT_smulL, hS, mul_zero]

/-- **Bracket closure** (even without trace hypotheses: every commutator has trace zero). -/
theorem traceZero_comm (S U : LinT) : TraceZero (commL S U) := trT_commL S U

/-- The identity has trace `3 ≠ 0`: `sl(T)` is a proper subspace of `gl(T)`. -/
theorem trT_idL : trT idL = 𝟙 + 𝟙 + 𝟙 := by
  show cx (fT t3a) t3a + cx (fT t3b) t3b + cx (fT t3c) t3c = _
  rw [cx_fT_aa, cx_fT_bb, cx_fT_cc]

/-! ## `derivZ` as a Lie algebra homomorphism (D2) -/

/-- The commutator of two maps `Z₄ → Z₄`: `[D₁, D₂] z = D₁ (D₂ z) − D₂ (D₁ z)`. -/
def commD (D₁ D₂ : Z4 → Z4) : Z4 → Z4 := fun z => addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z)))

/-- Coordinate matrix action in the order produced by `cx_apply`. -/
def mvA1 {α : Type} [Add α] [Mul α] (M : M3 α) (p1 p2 p3 : α) : α := p1 * M.m11 + p2 * M.m12 + p3 * M.m13
def mvA2 {α : Type} [Add α] [Mul α] (M : M3 α) (p1 p2 p3 : α) : α := p1 * M.m21 + p2 * M.m22 + p3 * M.m23
def mvA3 {α : Type} [Add α] [Mul α] (M : M3 α) (p1 p2 p3 : α) : α := p1 * M.m31 + p2 * M.m32 + p3 * M.m33

/-- Symbolic data: `z` (`0..7`), matrices `8..16` and `17..25`, vectors `17..19`, `20..22`. -/
def sMz1 : M3 PE := symM k8
def sMz2 : M3 PE := symM (vs k16)
def sMt : M3 PE := symM0 k8
def pn1 : PE := PE.var (vs k16)
def pn2 : PE := PE.var (vs (vs k16))
def pn3 : PE := PE.var (vs (vs (vs k16)))
def pb1 : PE := PE.var (vs (vs (vs (vs k16))))
def pb2 : PE := PE.var (vs (vs (vs (vs (vs k16)))))
def pb3 : PE := PE.var (vs (vs (vs (vs (vs (vs k16))))))

def cmG (D₁ D₂ : Z8 PE → Z8 PE) (z : Z8 PE) : Z8 PE := addG (D₁ (D₂ z)) (negG (D₂ (D₁ z)))

theorem c_derivZ_comm : checkZ (derivG PE.zero (mcommG sMz1 sMz2) sZ)
    (cmG (derivG PE.zero sMz1) (derivG PE.zero sMz2) sZ) = true := by decide +kernel
theorem c_derivZ_add : checkZ (derivG PE.zero (maddG sMz1 sMz2) sZ)
    (addG (derivG PE.zero sMz1 sZ) (derivG PE.zero sMz2 sZ)) = true := by decide +kernel
theorem c_derivZ_smul : checkZ (derivG PE.zero (msmulG pb3 sMz1) sZ)
    (smulG pb3 (derivG PE.zero sMz1 sZ)) = true := by decide +kernel

/-- Valuation `z, M, N`. -/
def valZM {K : Type} [CRing K] (z : Z8 K) (M N : M3 K) : TreeN → K := lookup (toL z ++ (mToL M ++ mToL N))

theorem derivZ_coords_comm (S U : LinT) (z : Z4) :
    toZ8 (commD (derivZ S) (derivZ U) z) = derivG 𝟘 (mcommG (mat S) (mat U)) (toZ8 z) := by
  unfold commD
  rw [toZ8_add, toZ8_neg, toZ8_derivZ, toZ8_derivZ, toZ8_derivZ, toZ8_derivZ]
  exact (eqZ_of_check (valZM (toZ8 z) (mat S) (mat U)) c_derivZ_comm).symm

/-- **`derivZ` is a Lie algebra homomorphism** (both the `T`- and the contragredient
`T*`-component): `derivZ [S, U] = [derivZ S, derivZ U]`. -/
theorem derivZ_commL (S U : LinT) : derivZ (commL S U) = commD (derivZ S) (derivZ U) := by
  funext z
  apply Z4_ext
  rw [derivZ_coords_comm, toZ8_derivZ, mat_commL]

theorem derivZ_addL (S U : LinT) (z : Z4) : derivZ (addL S U) z = addZ (derivZ S z) (derivZ U z) := by
  apply Z4_ext
  rw [toZ8_add, toZ8_derivZ, toZ8_derivZ, toZ8_derivZ, mat_addL]
  exact eqZ_of_check (valZM (toZ8 z) (mat S) (mat U)) c_derivZ_add

theorem derivZ_smulL (c : QStar) (S : LinT) (z : Z4) : derivZ (smulL c S) z = smulZ c (derivZ S z) := by
  apply Z4_ext
  rw [toZ8_smul, toZ8_derivZ, toZ8_derivZ, mat_smulL]
  exact eqZ_of_check (lookup (toL (toZ8 z) ++ (mToL (mat S) ++ [𝟘, 𝟘, 𝟘, 𝟘, 𝟘, c]))) c_derivZ_smul

/-- **Faithfulness**: `S ↦ derivZ S` is injective (already on the `T`-component). -/
theorem derivZ_injective {S U : LinT} (h : derivZ S = derivZ U) : S = U :=
  LinT_ext fun x => congrArg Z4.x (congrFun h ⟨𝟘, x, zeroD, 𝟘⟩)

/-- The commutator of two `derivZ` is always a derivation (its generator has trace zero), even if
the factors are not derivations. -/
theorem derivZ_comm_derivation (S U : LinT) : IsDerivation (commD (derivZ S) (derivZ U)) := by
  rw [← derivZ_commL]
  exact (derivZ_iff _).mpr (trT_commL S U)

/-- **D2 summary**: on the trace-zero endomorphisms, `derivZ` is a faithful Lie algebra homomorphism
into the derivations of the oriented Zorn product. -/
theorem derivZ_lie_hom :
    (∀ S : LinT, TraceZero S → IsDerivation (derivZ S)) ∧
    (∀ S U : LinT, derivZ (commL S U) = commD (derivZ S) (derivZ U)) ∧
    (∀ S U : LinT, derivZ S = derivZ U → S = U) ∧
    (∀ S : LinT, IsDerivation (derivZ S) → TraceZero S) :=
  ⟨fun S h => (derivZ_iff S).mpr h, derivZ_commL, fun _ _ h => derivZ_injective h,
   fun S h => (derivZ_iff S).mp h⟩

/-! ## D3: mixed commutators -/

/-- `x ↦ β(x) ν`. -/
def outerL (ν : TT) (β : TD) : LinT where
  fn := fun x => smulT (β.fn x) ν
  map_add := fun x y => by
    rw [β.map_add]
    exact TT_ext fun i => right_distrib _ _ _
  map_smul := fun c x => by
    rw [β.map_smul]
    exact TT_ext fun i => mul_assoc _ _ _

/-- **The `[V, V*]` generator** `S(ν, β) = 3 ν ⊗ β − β(ν) · id` (trace zero, `trT_sOf`). -/
def sOf (ν : TT) (β : TD) : LinT := addL (smulL (𝟙 + 𝟙 + 𝟙) (outerL ν β)) (smulL (-(β.fn ν)) idL)

def idM {α : Type} (z o : α) : M3 α := ⟨o, z, z, z, o, z, z, z, o⟩

theorem mat_idL : mat idL = idM 𝟘 𝟙 :=
  m3_ext cx_fT_aa cx_fT_ba cx_fT_ca cx_fT_ab cx_fT_bb cx_fT_cb cx_fT_ac cx_fT_bc cx_fT_cc

/-- Generic outer product matrix `(ν ⊗ β)ᵢⱼ = βⱼ νᵢ`. -/
def outerM {α : Type} [Mul α] (n1 n2 n3 b1 b2 b3 : α) : M3 α :=
  ⟨b1 * n1, b2 * n1, b3 * n1, b1 * n2, b2 * n2, b3 * n2, b1 * n3, b2 * n3, b3 * n3⟩

theorem mat_outerL (ν : TT) (β : TD) :
    mat (outerL ν β) = outerM (cx ν t3a) (cx ν t3b) (cx ν t3c) (cl β t3a) (cl β t3b) (cl β t3c) := rfl

def sMatG {α : Type} [Add α] [Mul α] [Neg α] (z o n1 n2 n3 b1 b2 b3 : α) : M3 α :=
  maddG (msmulG (o + o + o) (outerM n1 n2 n3 b1 b2 b3)) (msmulG (-dot3 b1 b2 b3 n1 n2 n3) (idM z o))

theorem mat_sOf (ν : TT) (β : TD) :
    mat (sOf ν β) = sMatG 𝟘 𝟙 (cx ν t3a) (cx ν t3b) (cx ν t3c) (cl β t3a) (cl β t3b) (cl β t3c) := by
  unfold sOf
  rw [mat_addL, mat_smulL, mat_smulL, mat_outerL, mat_idL, evalD]
  rfl

theorem c_tr_sMat : polyCheck (tr3 (sMatG PE.zero PE.one pn1 pn2 pn3 pb1 pb2 pb3)) PE.zero = true := by
  decide +kernel

/-- Valuation `z, M, ν, β` (`M` at `8..16`, `ν` at `17..19`, `β` at `20..22`). -/
def valD3 {K : Type} [CRing K] (z : Z8 K) (M : M3 K) (n1 n2 n3 b1 b2 b3 : K) : TreeN → K :=
  lookup (toL z ++ (mToL M ++ [n1, n2, n3, b1, b2, b3]))

theorem trT_sOf (ν : TT) (β : TD) : trT (sOf ν β) = 𝟘 := by
  unfold trT
  rw [mat_sOf]
  exact polyCheck_sound (valD3 (toZ8 zeroZ) (mat idL) (cx ν t3a) (cx ν t3b) (cx ν t3c) (cl β t3a) (cl β t3b)
    (cl β t3c)) c_tr_sMat

theorem c_DN : checkZ (cmG (derivG PE.zero sMt) (dNuG pn1 pn2 pn3) sZ)
    (dNuG (mvA1 sMt pn1 pn2 pn3) (mvA2 sMt pn1 pn2 pn3) (mvA3 sMt pn1 pn2 pn3) sZ) = true := by
  decide +kernel
theorem c_DB : checkZ (cmG (derivG PE.zero sMt) (dBeG pb1 pb2 pb3) sZ)
    (dBeG (-dot3 pb1 pb2 pb3 sMt.m11 sMt.m21 sMt.m31) (-dot3 pb1 pb2 pb3 sMt.m12 sMt.m22 sMt.m32)
      (-dot3 pb1 pb2 pb3 sMt.m13 sMt.m23 sMt.m33) sZ) = true := by
  decide +kernel
theorem c_NB : checkZ (cmG (dNuG pn1 pn2 pn3) (dBeG pb1 pb2 pb3) sZ)
    (derivG PE.zero (sMatG PE.zero PE.one pn1 pn2 pn3 pb1 pb2 pb3) sZ) = true := by
  decide +kernel
theorem c_NN : checkZ (cmG (dNuG pn1 pn2 pn3) (dNuG pb1 pb2 pb3) sZ)
    (dBeG ((PE.one + PE.one) * crs pn2 pn3 pb2 pb3) ((PE.one + PE.one) * crs pn3 pn1 pb3 pb1)
      ((PE.one + PE.one) * crs pn1 pn2 pb1 pb2) sZ) = true := by
  decide +kernel
theorem c_BB : checkZ (cmG (dBeG pn1 pn2 pn3) (dBeG pb1 pb2 pb3) sZ)
    (dNuG (-(PE.one + PE.one) * crs pn2 pn3 pb2 pb3) (-(PE.one + PE.one) * crs pn3 pn1 pb3 pb1)
      (-(PE.one + PE.one) * crs pn1 pn2 pb1 pb2) sZ) = true := by
  decide +kernel

section Coord
variable {K : Type} [CRing K]

theorem DN_coord (M : M3 K) (h : tr3 M = 𝟘) (z : Z8 K) (n1 n2 n3 : K) :
    addG (derivG 𝟘 M (dNuG n1 n2 n3 z)) (negG (dNuG n1 n2 n3 (derivG 𝟘 M z))) =
      dNuG (mvA1 M n1 n2 n3) (mvA2 M n1 n2 n3) (mvA3 M n1 n2 n3) z := by
  rw [← traceless_eq h]
  exact eqZ_of_check (valD3 z M n1 n2 n3 𝟘 𝟘 𝟘) c_DN

theorem DB_coord (M : M3 K) (h : tr3 M = 𝟘) (z : Z8 K) (b1 b2 b3 : K) :
    addG (derivG 𝟘 M (dBeG b1 b2 b3 z)) (negG (dBeG b1 b2 b3 (derivG 𝟘 M z))) =
      dBeG (-dot3 b1 b2 b3 M.m11 M.m21 M.m31) (-dot3 b1 b2 b3 M.m12 M.m22 M.m32)
        (-dot3 b1 b2 b3 M.m13 M.m23 M.m33) z := by
  rw [← traceless_eq h]
  exact eqZ_of_check (valD3 z M 𝟘 𝟘 𝟘 b1 b2 b3) c_DB

end Coord

/-- **`[D_S, D_ν] = D_{S ν}`** for trace-zero `S`. -/
theorem comm_derivZ_derivNu {S : LinT} (hS : TraceZero S) (ν : TT) :
    commD (derivZ S) (derivNu ν) = derivNu (S.fn ν) := by
  funext z
  apply Z4_ext
  unfold commD
  rw [toZ8_add, toZ8_neg, toZ8_derivZ, toZ8_derivNu, toZ8_derivNu, toZ8_derivZ, toZ8_derivNu,
    cx_apply S ν t3a, cx_apply S ν t3b, cx_apply S ν t3c]
  exact DN_coord (mat S) hS (toZ8 z) _ _ _

theorem cl_negprec (S : LinT) (β : TD) (j : Child three) :
    cl (negD (precD S β)) j = -dot3 (cl β t3a) (cl β t3b) (cl β t3c) (cx (S.fn (fT j)) t3a)
      (cx (S.fn (fT j)) t3b) (cx (S.fn (fT j)) t3c) := by
  show -(β.fn (S.fn (fT j))) = _
  rw [evalD]

/-- **`[D_S, D'_β] = D'_{−β ∘ S}`** for trace-zero `S` (contragredient action). -/
theorem comm_derivZ_derivBe {S : LinT} (hS : TraceZero S) (β : TD) :
    commD (derivZ S) (derivBe β) = derivBe (negD (precD S β)) := by
  funext z
  apply Z4_ext
  unfold commD
  rw [toZ8_add, toZ8_neg, toZ8_derivZ, toZ8_derivBe, toZ8_derivBe, toZ8_derivZ, toZ8_derivBe, cl_negprec,
    cl_negprec, cl_negprec]
  exact DB_coord (mat S) hS (toZ8 z) _ _ _

/-- **`[D_ν, D'_β] = D_{S(ν, β)}`** with `S(ν, β) = 3 ν ⊗ β − β(ν) id` (trace zero). -/
theorem comm_derivNu_derivBe (ν : TT) (β : TD) :
    commD (derivNu ν) (derivBe β) = derivZ (sOf ν β) := by
  funext z
  apply Z4_ext
  unfold commD
  rw [toZ8_add, toZ8_neg, toZ8_derivNu, toZ8_derivBe, toZ8_derivBe, toZ8_derivNu, toZ8_derivZ, mat_sOf]
  exact eqZ_of_check (valD3 (toZ8 z) (mat idL) (cx ν t3a) (cx ν t3b) (cx ν t3c) (cl β t3a) (cl β t3b)
    (cl β t3c)) c_NB

/-- **`[D_ν, D_μ] = D'_{2 ν × μ}`**. -/
theorem comm_derivNu_derivNu (ν μ : TT) :
    commD (derivNu ν) (derivNu μ) = derivBe (smulD (𝟙 + 𝟙) (crossTT ν μ)) := by
  funext z
  apply Z4_ext
  unfold commD
  rw [toZ8_add, toZ8_neg, toZ8_derivNu, toZ8_derivNu, toZ8_derivNu, toZ8_derivNu, toZ8_derivBe]
  show _ = dBeG ((𝟙 + 𝟙) * cl (crossTT ν μ) t3a) ((𝟙 + 𝟙) * cl (crossTT ν μ) t3b)
    ((𝟙 + 𝟙) * cl (crossTT ν μ) t3c) (toZ8 z)
  rw [cl_crossTT_a, cl_crossTT_b, cl_crossTT_c]
  exact eqZ_of_check (valD3 (toZ8 z) (mat idL) (cx ν t3a) (cx ν t3b) (cx ν t3c) (cx μ t3a) (cx μ t3b)
    (cx μ t3c)) c_NN

/-- **`[D'_β, D'_γ] = D_{−2 β × γ}`**. -/
theorem comm_derivBe_derivBe (β γ : TD) :
    commD (derivBe β) (derivBe γ) = derivNu (smulT (-(𝟙 + 𝟙)) (crossDD β γ)) := by
  funext z
  apply Z4_ext
  unfold commD
  rw [toZ8_add, toZ8_neg, toZ8_derivBe, toZ8_derivBe, toZ8_derivBe, toZ8_derivBe, toZ8_derivNu]
  show _ = dNuG (-(𝟙 + 𝟙) * cx (crossDD β γ) t3a) (-(𝟙 + 𝟙) * cx (crossDD β γ) t3b)
    (-(𝟙 + 𝟙) * cx (crossDD β γ) t3c) (toZ8 z)
  unfold crossDD
  rw [cx_mkT_a, cx_mkT_b, cx_mkT_c]
  exact eqZ_of_check (valD3 (toZ8 z) (mat idL) (cl β t3a) (cl β t3b) (cl β t3c) (cl γ t3a) (cl γ t3b)
    (cl γ t3c)) c_BB

/-! ### The `8 + 3 + 3` parameter family -/

/-- `D(S, ν, β) = derivZ S + derivNu ν + derivBe β`. -/
def derivFam (S : LinT) (ν : TT) (β : TD) (z : Z4) : Z4 :=
  addZ (addZ (derivZ S z) (derivNu ν z)) (derivBe β z)

/-- Every member of the family with trace-zero `S` is a derivation. -/
theorem derivFam_derivation {S : LinT} (hS : TraceZero S) (ν : TT) (β : TD) :
    IsDerivation (derivFam S ν β) :=
  derivation_add (derivation_add ((derivZ_iff S).mpr hS) (derivNu_derivation ν)) (derivBe_derivation β)

/-- Coordinates of the family. -/
def famG {α : Type} [Add α] [Mul α] [Neg α] (zr : α) (M : M3 α) (n1 n2 n3 b1 b2 b3 : α) (z : Z8 α) : Z8 α :=
  addG (addG (derivG zr M z) (dNuG n1 n2 n3 z)) (dBeG b1 b2 b3 z)

theorem toZ8_derivFam (S : LinT) (ν : TT) (β : TD) (z : Z4) :
    toZ8 (derivFam S ν β z) = famG 𝟘 (mat S) (cx ν t3a) (cx ν t3b) (cx ν t3c) (cl β t3a) (cl β t3b) (cl β t3c)
      (toZ8 z) := by
  unfold derivFam famG
  rw [toZ8_add, toZ8_add, toZ8_derivZ, toZ8_derivNu, toZ8_derivBe]

/-- Test points `e_a`, `e_{x₁}`, `e_{x₂}`, `e_{x₃}` (generic). -/
def ptA {α : Type} (z o : α) : Z8 α := ⟨o, z, z, z, z, z, z, z⟩
def ptX1 {α : Type} (z o : α) : Z8 α := ⟨z, o, z, z, z, z, z, z⟩
def ptX2 {α : Type} (z o : α) : Z8 α := ⟨z, z, o, z, z, z, z, z⟩
def ptX3 {α : Type} (z o : α) : Z8 α := ⟨z, z, z, o, z, z, z, z⟩

theorem c_readA : checkZ (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 (ptA PE.zero PE.one))
    ⟨PE.zero, -pn1, -pn2, -pn3, pb1, pb2, pb3, PE.zero⟩ = true := by decide +kernel
theorem c_readX1 : checkZ (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 (ptX1 PE.zero PE.one))
    ⟨-pb1, sMz1.m11, sMz1.m21, sMz1.m31, PE.zero, -pn3, pn2, pb1⟩ = true := by decide +kernel
theorem c_readX2 : checkZ (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 (ptX2 PE.zero PE.one))
    ⟨-pb2, sMz1.m12, sMz1.m22, sMz1.m32, pn3, PE.zero, -pn1, pb2⟩ = true := by decide +kernel
theorem c_readX3 : checkZ (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 (ptX3 PE.zero PE.one))
    ⟨-pb3, sMz1.m13, sMz1.m23, sMz1.m33, -pn2, pn1, PE.zero, pb3⟩ = true := by decide +kernel

/-- Valuation `M` at `8..16`, `ν` at `17..19`, `β` at `20..22` (no `z`). -/
def valF {K : Type} [CRing K] (M : M3 K) (n1 n2 n3 b1 b2 b3 : K) : TreeN → K :=
  valD3 ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ M n1 n2 n3 b1 b2 b3

section Read
variable {K : Type} [CRing K] (M : M3 K) (n1 n2 n3 b1 b2 b3 : K)
theorem read_A : famG 𝟘 M n1 n2 n3 b1 b2 b3 (ptA 𝟘 𝟙) = ⟨𝟘, -n1, -n2, -n3, b1, b2, b3, 𝟘⟩ :=
  eqZ_of_check (valF M n1 n2 n3 b1 b2 b3) c_readA
theorem read_X1 : famG 𝟘 M n1 n2 n3 b1 b2 b3 (ptX1 𝟘 𝟙) = ⟨-b1, M.m11, M.m21, M.m31, 𝟘, -n3, n2, b1⟩ :=
  eqZ_of_check (valF M n1 n2 n3 b1 b2 b3) c_readX1
theorem read_X2 : famG 𝟘 M n1 n2 n3 b1 b2 b3 (ptX2 𝟘 𝟙) = ⟨-b2, M.m12, M.m22, M.m32, n3, 𝟘, -n1, b2⟩ :=
  eqZ_of_check (valF M n1 n2 n3 b1 b2 b3) c_readX2
theorem read_X3 : famG 𝟘 M n1 n2 n3 b1 b2 b3 (ptX3 𝟘 𝟙) = ⟨-b3, M.m13, M.m23, M.m33, -n2, n1, 𝟘, b3⟩ :=
  eqZ_of_check (valF M n1 n2 n3 b1 b2 b3) c_readX3
end Read

theorem neg_inj' {a b : QStar} (h : -a = -b) : a = b := by
  have e := congrArg Neg.neg h
  rw [neg_neg, neg_neg] at e
  exact e

/-- **Injectivity of the `8 + 3 + 3` parameterisation**: `D(S, ν, β)` determines `S`, `ν` and `β`
(`S` here is an arbitrary linear map; for trace-zero `S` this is an injective parameterisation of a
`14`-parameter family of derivations). -/
theorem derivFam_injective {S S' : LinT} {ν ν' : TT} {β β' : TD}
    (h : derivFam S ν β = derivFam S' ν' β') : S = S' ∧ ν = ν' ∧ β = β' := by
  have read : ∀ p : Z8 QStar, famG 𝟘 (mat S) (cx ν t3a) (cx ν t3b) (cx ν t3c) (cl β t3a) (cl β t3b) (cl β t3c) p =
      famG 𝟘 (mat S') (cx ν' t3a) (cx ν' t3b) (cx ν' t3c) (cl β' t3a) (cl β' t3b) (cl β' t3c) p := fun p => by
    have e := congrArg toZ8 (congrFun h (ofZ8 p))
    rw [toZ8_derivFam, toZ8_derivFam, toZ8_ofZ8] at e
    exact e
  have hA := read (ptA 𝟘 𝟙)
  have h1 := read (ptX1 𝟘 𝟙)
  have h2 := read (ptX2 𝟘 𝟙)
  have h3 := read (ptX3 𝟘 𝟙)
  rw [read_A, read_A] at hA
  rw [read_X1, read_X1] at h1
  rw [read_X2, read_X2] at h2
  rw [read_X3, read_X3] at h3
  refine ⟨LinT_ext_mat (m3_ext (congrArg Z8.x1 h1) (congrArg Z8.x1 h2) (congrArg Z8.x1 h3)
    (congrArg Z8.x2 h1) (congrArg Z8.x2 h2) (congrArg Z8.x2 h3) (congrArg Z8.x3 h1) (congrArg Z8.x3 h2)
    (congrArg Z8.x3 h3)), TT_ext_cx (neg_inj' (congrArg Z8.x1 hA)) (neg_inj' (congrArg Z8.x2 hA))
    (neg_inj' (congrArg Z8.x3 hA)), TD_ext_cl (congrArg Z8.l1 hA) (congrArg Z8.l2 hA) (congrArg Z8.l3 hA)⟩

end Zorn
end LocalStar
end
