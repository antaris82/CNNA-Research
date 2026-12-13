module

public import LocalStar.ResponseFullLieClassification
public import LocalStar.HistProjection

@[expose] public section

/-!
# Task 39, Phase C — the transported product, the transported bracket and `gl_b(QStar)`

**Carriers.**  `Op b` (the root-retained star; at `b = four` five vertices) with the existing
`opMul`, `comm`; the leaf-leaf matrices `COp b = Child b → Child b → QStar` with the *ordinary*
finite product `mulC` (`sumC b`), commutator `commC`, and pointwise `addC`, `smulC`, `zeroCO`.  At
`b = four`, `mulC` and `commC` are definitionally the existing `HistLie.cmulC`, `HistLie.ccommC`
(`mulC_four`, `commC_four`).

**Transported product** (`comp_opMul`, `comp_opMul_star`).  For `DoubleZero` operators `X, Y` with
leaf blocks `K = comp X`, `L = comp Y`:

`comp (opMul X Y) = K L + r_K c_Lᵀ = K G L`,

with row sums `r_K(i) = Σ_j K(i,j)`, column sums `c_L(j) = Σ_i L(i,j)` and the incidence Gram
`G(i,j) = δ_ij + 1` (`gramG`, equal to the existing `gramCoord`).  Hence the transported product is
the Gram-twisted product `K ⋆ L = K G L` (`starC`) and the transported bracket is
`[K, L]_⋆ = K G L − L G K` (`starComm`, `comp_comm`).  `⋆` is associative (`starC_assoc`) and
bilinear; the transported bracket satisfies Jacobi (`starComm_jacobi`, proved by transport of
`comm_jacobi` through the coordinate bijection).

**`G` is invertible** (`gram_gInv`, `gInv_gram`): `G⁻¹ = I − s J` with
`s = (1 + b)⁻¹` (`sInv`; the divisor `1 + b = natCast (succ b)` is nonzero by characteristic zero);
at `b = four`, `s = 1/5`.

**The `gl_b` isomorphism.**  `phiC K = K G` and `psiC A = A G⁻¹` are mutually inverse
(`phiC_psiC`, `psiC_phiC`), linear, and turn `⋆` into the ordinary product (`phiC_star`) and the
transported bracket into the ordinary matrix commutator (`phiC_starComm`).  Composed with the
coordinate bijection of Phase B, `PhiZ X = (comp X) G` is a bracket-preserving linear bijection from
`LieGen RespFam` (= `DoubleZero`) onto **all** of `COp b` with the ordinary commutator, with inverse
`PsiZ A = ecomb (A G⁻¹)` (`gl_iso`, and at `b = four`, `gl4_iso`: `LieGen RespFam ≅ gl_4(QStar)`).
It even preserves the associative product `opMul` (`PhiZ_mul`).

**Unit.**  The `DoubleZero` algebra has the unit `uDZ = I − s J` on the `b + 1` vertices (the
projector onto the sum-zero potentials): `uDZ` is `DoubleZero`, a two-sided unit for `opMul` on
`DoubleZero` (`uDZ_mul`, `mul_uDZ`), `comp uDZ = G⁻¹`, and it differs from the ordinary identity
(`uDZ_ne_id`).

**Negative control** (`comp_not_hom`, `comp_not_hom_four`).  For distinct children the leaf blocks
of the singleton responses are diagonal, so their ordinary commutator vanishes, while
`comp (comm R_i R_j)` has the entry `1` at `(i, j)`: the grounded compression `comp` is a linear
bijection on `DoubleZero` but not an ordinary Lie homomorphism; only the transported bracket `⋆`
is preserved.  The Task 38 historical operators `histJ i j` are, in the same way, transported
brackets of leaf blocks (`histJ_starComm`); the Task 38 transverse projection results (`proj_defect`,
`cLieGen_not_hom`) are unchanged.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace FullLie

open PolyId Zorn Origin

variable {b : TreeN}

/-! ## Ordinary leaf-leaf matrix operations -/

/-- The ordinary product of leaf-leaf matrices (finite sum `sumC b`). -/
def mulC (M N : COp b) : COp b := fun i j => sumC b (fun l => M i l * N l j)

/-- The ordinary matrix commutator. -/
def commC (M N : COp b) : COp b := fun i j => mulC M N i j + -mulC N M i j

def addC (M N : COp b) : COp b := fun i j => M i j + N i j
def smulC (c : QStar) (M : COp b) : COp b := fun i j => c * M i j
def zeroCO : COp b := fun _ _ => 𝟘

/-- The identity leaf-leaf matrix. -/
def idC : COp b := fun i j => delta j 𝟙 i

theorem mulC_four (M N : COp four) : mulC M N = HistLie.cmulC M N := rfl
theorem commC_four (M N : COp four) : commC M N = HistLie.ccommC M N := rfl

theorem mulC_assoc (A B C : COp b) : mulC (mulC A B) C = mulC A (mulC B C) := by
  funext i j
  show sumC b (fun l => sumC b (fun m => A i m * B m l) * C l j) =
    sumC b (fun m => A i m * sumC b (fun l => B m l * C l j))
  rw [sumC_congr (fun l => (sumC_mul_right b (C l j) (fun m => A i m * B m l)).symm), sumC_swap]
  refine sumC_congr fun m => ?_
  rw [← sumC_mul_left]
  exact sumC_congr fun l => mul_assoc _ _ _

theorem mulC_idC (A : COp b) : mulC A idC = A := funext fun i => funext fun j => sumC_mul_delta j (fun l => A i l)

theorem idC_mulC (A : COp b) : mulC idC A = A :=
  funext fun i => funext fun j => sumC_delta_mul' i (fun l => A l j)

theorem mulC_add_left (A B C : COp b) : mulC (addC A B) C = addC (mulC A C) (mulC B C) :=
  funext fun i => funext fun j => by
    show sumC b (fun l => (A i l + B i l) * C l j) = sumC b (fun l => A i l * C l j) + sumC b (fun l => B i l * C l j)
    rw [← sumC_add]
    exact sumC_congr fun l => right_distrib _ _ _

theorem mulC_add_right (A B C : COp b) : mulC C (addC A B) = addC (mulC C A) (mulC C B) :=
  funext fun i => funext fun j => by
    show sumC b (fun l => C i l * (A l j + B l j)) = sumC b (fun l => C i l * A l j) + sumC b (fun l => C i l * B l j)
    rw [← sumC_add]
    exact sumC_congr fun l => left_distrib _ _ _

theorem mulC_smul_left (c : QStar) (A B : COp b) : mulC (smulC c A) B = smulC c (mulC A B) :=
  funext fun i => funext fun j => by
    show sumC b (fun l => (c * A i l) * B l j) = c * sumC b (fun l => A i l * B l j)
    rw [← sumC_mul_left]
    exact sumC_congr fun l => mul_assoc _ _ _

theorem mulC_smul_right (c : QStar) (A B : COp b) : mulC A (smulC c B) = smulC c (mulC A B) :=
  funext fun i => funext fun j => by
    show sumC b (fun l => A i l * (c * B l j)) = c * sumC b (fun l => A i l * B l j)
    rw [← sumC_mul_left]
    exact sumC_congr fun l => mul_left_comm _ _ _

theorem mulC_zero_left (A : COp b) : mulC zeroCO A = zeroCO :=
  funext fun _ => funext fun _ => sumC_eq_zero fun _ => zero_mul _

theorem mulC_sub_left (A B C : COp b) (i j : Child b) :
    mulC (fun i j => A i j + -B i j) C i j = mulC A C i j + -mulC B C i j := by
  show sumC b (fun l => (A i l + -B i l) * C l j) = sumC b (fun l => A i l * C l j) + -sumC b (fun l => B i l * C l j)
  rw [← sumC_sub]
  exact sumC_congr fun l => by rw [right_distrib, neg_mul]

/-! ## Row and column sums, the incidence Gram and the transported product -/

def rowS (K : COp b) (i : Child b) : QStar := sumC b (fun j => K i j)
def colS (L : COp b) (j : Child b) : QStar := sumC b (fun i => L i j)

/-- The incidence Gram `G(i,j) = δ_ij + 1`. -/
def gramG : COp b := fun i j => delta j 𝟙 i + 𝟙

theorem gramG_eq_gramCoord (i j : Child b) : gramG i j = gramCoord i j := (gramCoord_eq i j).symm

theorem mulC_gram (K : COp b) (i j : Child b) : mulC K gramG i j = K i j + rowS K i := by
  show sumC b (fun l => K i l * (delta j 𝟙 l + 𝟙)) = _
  rw [sumC_congr (fun l => by rw [left_distrib, mul_one]), sumC_add, sumC_mul_delta j (fun l => K i l)]
  rfl

theorem gram_mulC (N : COp b) (i j : Child b) : mulC gramG N i j = N i j + colS N j := by
  show sumC b (fun l => (delta l 𝟙 i + 𝟙) * N l j) = _
  rw [sumC_congr (fun l => by rw [right_distrib, one_mul]), sumC_add, sumC_delta_mul' i (fun l => N l j)]
  rfl

/-- The Gram-twisted product `K ⋆ L = K G L`. -/
def starC (K L : COp b) : COp b := mulC (mulC K gramG) L

/-- The transported bracket `[K, L]_⋆ = K G L − L G K`. -/
def starComm (K L : COp b) : COp b := fun i j => starC K L i j + -starC L K i j

/-- **`K ⋆ L = K L + r_K c_Lᵀ`.** -/
theorem starC_eq (K L : COp b) (i j : Child b) : starC K L i j = mulC K L i j + rowS K i * colS L j := by
  show sumC b (fun m => mulC K gramG i m * L m j) = _
  rw [sumC_congr (fun m => by rw [mulC_gram, right_distrib]), sumC_add, sumC_mul_left]
  rfl

/-- **The product induced by the five-vertex `opMul` on the leaf blocks**:
`comp (opMul X Y) = K L + r_K c_Lᵀ` for `DoubleZero` operators. -/
theorem comp_opMul {X Y : Op b} (hX : DoubleZero X) (hY : DoubleZero Y) (i j : Child b) :
    comp (opMul X Y) i j = mulC (comp X) (comp Y) i j + rowS (comp X) i * colS (comp Y) j := by
  show X (LV.leaf i) LV.center * Y LV.center (LV.leaf j) +
    sumC b (fun l => X (LV.leaf i) (LV.leaf l) * Y (LV.leaf l) (LV.leaf j)) = _
  rw [rowZero_leaf_center hX.1 i, colZero_center_leaf hY.2 j, neg_mul_neg, add_comm]
  rfl

/-- **Gram-twisted form** `comp (opMul X Y) = (comp X) G (comp Y)`. -/
theorem comp_opMul_star {X Y : Op b} (hX : DoubleZero X) (hY : DoubleZero Y) :
    comp (opMul X Y) = starC (comp X) (comp Y) :=
  funext fun i => funext fun j => by rw [comp_opMul hX hY, starC_eq]

/-- **Transported bracket**: `comp (comm X Y) = [comp X, comp Y]_⋆`. -/
theorem comp_comm {X Y : Op b} (hX : DoubleZero X) (hY : DoubleZero Y) :
    comp (comm X Y) = starComm (comp X) (comp Y) :=
  funext fun i => funext fun j => by
    show opMul X Y (LV.leaf i) (LV.leaf j) + -opMul Y X (LV.leaf i) (LV.leaf j) = _
    show comp (opMul X Y) i j + -comp (opMul Y X) i j = _
    rw [comp_opMul_star hX hY, comp_opMul_star hY hX]
    rfl

/-- Associativity of `⋆`. -/
theorem starC_assoc (K L M : COp b) : starC (starC K L) M = starC K (starC L M) := by
  show mulC (mulC (mulC (mulC K gramG) L) gramG) M = mulC (mulC K gramG) (mulC (mulC L gramG) M)
  rw [mulC_assoc (mulC K gramG) L gramG, mulC_assoc (mulC K gramG) (mulC L gramG) M]

theorem starC_add_left (K K' L : COp b) : starC (addC K K') L = addC (starC K L) (starC K' L) := by
  show mulC (mulC (addC K K') gramG) L = _
  rw [mulC_add_left, mulC_add_left]
  rfl

theorem starC_add_right (K L L' : COp b) : starC K (addC L L') = addC (starC K L) (starC K L') :=
  mulC_add_right L L' (mulC K gramG)

theorem starC_smul_left (c : QStar) (K L : COp b) : starC (smulC c K) L = smulC c (starC K L) := by
  show mulC (mulC (smulC c K) gramG) L = _
  rw [mulC_smul_left, mulC_smul_left]
  rfl

theorem starC_smul_right (c : QStar) (K L : COp b) : starC K (smulC c L) = smulC c (starC K L) :=
  mulC_smul_right c (mulC K gramG) L

/-- The transported bracket of transported brackets is the leaf block of the five-vertex double
commutator of the reconstructed operators. -/
theorem starComm_starComm_eq (K L M : COp b) :
    starComm K (starComm L M) = comp (comm (ecomb K) (comm (ecomb L) (ecomb M))) := by
  rw [comp_comm (ecomb_doubleZero K) (doubleZero_comm (ecomb_doubleZero L) (ecomb_doubleZero M)), comp_ecomb,
    comp_comm (ecomb_doubleZero L) (ecomb_doubleZero M), comp_ecomb, comp_ecomb]

/-- **Jacobi identity for the transported bracket.** -/
theorem starComm_jacobi (K L M : COp b) (i j : Child b) :
    starComm K (starComm L M) i j + starComm L (starComm M K) i j + starComm M (starComm K L) i j = 𝟘 := by
  rw [starComm_starComm_eq K L M, starComm_starComm_eq L M K, starComm_starComm_eq M K L]
  exact comm_jacobi _ _ _ _ _

/-! ## The inverse Gram `G⁻¹ = I − s J`, `s = (1 + b)⁻¹` -/

/-- The scalar `s = (1 + b)⁻¹` (`= 1/5` at `b = four`). -/
def sInv (b : TreeN) : QStar := inv (𝟙 + natCast b)

theorem pivot_ne_zero' (b : TreeN) : (𝟙 + natCast b : QStar) ≠ 𝟘 := natCast_succ_ne_zero b

theorem pivot_mul_sInv (b : TreeN) : (𝟙 + natCast b) * sInv b = 𝟙 := mul_inv_cancel' (pivot_ne_zero' b)

theorem sInv_ne_zero (b : TreeN) : sInv b ≠ 𝟘 := fun h => by
  have e := pivot_mul_sInv b
  rw [h, mul_zero] at e
  exact one_ne_zero' e.symm

/-- `G⁻¹ = I − s J`. -/
def gInv (b : TreeN) : COp b := fun i j => delta j 𝟙 i + -sInv b

theorem fl_c_ginv : polyCheck ((vv i0 + -vv i1) + (PE.one + -(vv i2 * vv i1)))
    (vv i0 + (PE.one + -((PE.one + vv i2) * vv i1))) = true := by decide +kernel

theorem one_sub_pivot (b : TreeN) (d : QStar) :
    (d + -sInv b) + (𝟙 + -(natCast b * sInv b)) = d := by
  have e : (d + -sInv b) + (𝟙 + -(natCast b * sInv b)) = d + (𝟙 + -((𝟙 + natCast b) * sInv b)) :=
    polyCheck_sound (lookup [d, sInv b, natCast b]) fl_c_ginv
  rw [e, pivot_mul_sInv, add_neg_cancel, add_zero]

theorem colS_gInv (j : Child b) : colS (gInv b) j = 𝟙 + -(natCast b * sInv b) := by
  show sumC b (fun i => delta j 𝟙 i + -sInv b) = _
  rw [sumC_sub, sumC_delta, sumC_const]

theorem rowS_gInv (i : Child b) : rowS (gInv b) i = 𝟙 + -(natCast b * sInv b) := by
  show sumC b (fun j => delta j 𝟙 i + -sInv b) = _
  rw [sumC_sub, sumC_congr (fun j => delta_comm i j), sumC_delta, sumC_const]

/-- **`G G⁻¹ = I`.** -/
theorem gram_gInv : mulC gramG (gInv b) = idC :=
  funext fun i => funext fun j => by rw [gram_mulC, colS_gInv]; exact one_sub_pivot b _

/-- **`G⁻¹ G = I`.** -/
theorem gInv_gram : mulC (gInv b) gramG = idC :=
  funext fun i => funext fun j => by rw [mulC_gram, rowS_gInv]; exact one_sub_pivot b _

/-! ## The isomorphism with the ordinary matrix algebra -/

/-- `K ↦ K G`. -/
def phiC (K : COp b) : COp b := mulC K gramG

/-- `A ↦ A G⁻¹`. -/
def psiC (A : COp b) : COp b := mulC A (gInv b)

theorem phiC_psiC (A : COp b) : phiC (psiC A) = A := by
  show mulC (mulC A (gInv b)) gramG = A
  rw [mulC_assoc, gInv_gram, mulC_idC]

theorem psiC_phiC (K : COp b) : psiC (phiC K) = K := by
  show mulC (mulC K gramG) (gInv b) = K
  rw [mulC_assoc, gram_gInv, mulC_idC]

theorem phiC_add (K L : COp b) : phiC (addC K L) = addC (phiC K) (phiC L) := mulC_add_left K L gramG
theorem phiC_smul (c : QStar) (K : COp b) : phiC (smulC c K) = smulC c (phiC K) := mulC_smul_left c K gramG
theorem phiC_zero : phiC (zeroCO : COp b) = zeroCO := mulC_zero_left gramG

/-- **`(K ⋆ L) G = (K G)(L G)`.** -/
theorem phiC_star (K L : COp b) : phiC (starC K L) = mulC (phiC K) (phiC L) := by
  show mulC (mulC (mulC K gramG) L) gramG = mulC (mulC K gramG) (mulC L gramG)
  rw [mulC_assoc]

/-- **The transported bracket becomes the ordinary commutator.** -/
theorem phiC_starComm (K L : COp b) : phiC (starComm K L) = commC (phiC K) (phiC L) :=
  funext fun i => funext fun j => by
    show mulC (fun i j => starC K L i j + -starC L K i j) gramG i j = _
    rw [mulC_sub_left]
    show phiC (starC K L) i j + -phiC (starC L K) i j = _
    rw [phiC_star, phiC_star]
    rfl

/-- The composite `X ↦ (comp X) G` from the root-retained algebra to the ordinary matrices. -/
def PhiZ (X : Op b) : COp b := phiC (comp X)

/-- Its inverse `A ↦ ecomb (A G⁻¹)`. -/
def PsiZ (A : COp b) : Op b := ecomb (psiC A)

theorem PhiZ_comm {X Y : Op b} (hX : DoubleZero X) (hY : DoubleZero Y) :
    PhiZ (comm X Y) = commC (PhiZ X) (PhiZ Y) := by
  show phiC (comp (comm X Y)) = _
  rw [comp_comm hX hY, phiC_starComm]
  rfl

theorem PhiZ_mul {X Y : Op b} (hX : DoubleZero X) (hY : DoubleZero Y) :
    PhiZ (opMul X Y) = mulC (PhiZ X) (PhiZ Y) := by
  show phiC (comp (opMul X Y)) = _
  rw [comp_opMul_star hX hY, phiC_star]
  rfl

theorem PhiZ_add (X Y : Op b) : PhiZ (opAdd X Y) = addC (PhiZ X) (PhiZ Y) := phiC_add (comp X) (comp Y)
theorem PhiZ_smul (c : QStar) (X : Op b) : PhiZ (opSmul c X) = smulC c (PhiZ X) := phiC_smul c (comp X)
theorem PhiZ_zero : PhiZ (opZero : Op b) = zeroCO := phiC_zero

theorem PhiZ_PsiZ (A : COp b) : PhiZ (PsiZ A) = A := by
  show phiC (comp (ecomb (psiC A))) = A
  rw [comp_ecomb, phiC_psiC]

theorem PsiZ_PhiZ {X : Op b} (hX : DoubleZero X) : PsiZ (PhiZ X) = X := by
  show ecomb (psiC (phiC (comp X))) = X
  rw [psiC_phiC]
  exact (doubleZero_recon hX).symm

/-- **The classification as a Lie algebra (every arity)**: `X ↦ (comp X) G` is a linear,
bracket-preserving bijection from `LieGen RespFam` onto the ordinary matrix Lie algebra
`(COp b, commC)`, with inverse `A ↦ ecomb (A G⁻¹)`. -/
theorem gl_iso :
    (∀ X Y : Op b, LieGen RespFam X → LieGen RespFam Y → PhiZ (comm X Y) = commC (PhiZ X) (PhiZ Y)) ∧
    (∀ X Y : Op b, PhiZ (opAdd X Y) = addC (PhiZ X) (PhiZ Y)) ∧
    (∀ (c : QStar) (X : Op b), PhiZ (opSmul c X) = smulC c (PhiZ X)) ∧
    PhiZ (opZero : Op b) = zeroCO ∧
    (∀ A : COp b, LieGen RespFam (PsiZ A) ∧ PhiZ (PsiZ A) = A) ∧
    (∀ X : Op b, LieGen RespFam X → PsiZ (PhiZ X) = X) :=
  ⟨fun _ _ hX hY => PhiZ_comm (lieGen_respFam_doubleZero hX) (lieGen_respFam_doubleZero hY),
   PhiZ_add, PhiZ_smul, PhiZ_zero, fun A => ⟨ecomb_mem respFam_rI _, PhiZ_PsiZ A⟩,
   fun _ hX => PsiZ_PhiZ (lieGen_respFam_doubleZero hX)⟩

/-- **`LieGen RespFam ≅ gl_4(QStar)`** at `b = four`, with the ordinary commutator
`HistLie.ccommC` of `4 × 4` leaf matrices and `G⁻¹ = I − (1/5) J`. -/
theorem gl4_iso :
    (∀ X Y : Op four, LieGen RespFam X → LieGen RespFam Y →
      PhiZ (comm X Y) = HistLie.ccommC (PhiZ X) (PhiZ Y)) ∧
    (∀ X Y : Op four, PhiZ (opAdd X Y) = addC (PhiZ X) (PhiZ Y)) ∧
    (∀ (c : QStar) (X : Op four), PhiZ (opSmul c X) = smulC c (PhiZ X)) ∧
    (∀ A : COp four, LieGen RespFam (PsiZ A) ∧ PhiZ (PsiZ A) = A) ∧
    (∀ X : Op four, LieGen RespFam X → PsiZ (PhiZ X) = X) ∧
    sInv four = inv (𝟙 + natCast four) :=
  ⟨gl_iso.1, gl_iso.2.1, gl_iso.2.2.1, gl_iso.2.2.2.2.1, gl_iso.2.2.2.2.2, rfl⟩

/-! ## The unit of the `DoubleZero` algebra -/

/-- `uDZ = I − s J` on the `b + 1` vertices (the projector onto the sum-zero potentials). -/
def uDZ (b : TreeN) : Op b := fun u w => dV w u + -sInv b

/-- The ordinary identity on the vertex carrier. -/
def idV (b : TreeN) : Op b := fun u w => dV w u

theorem sumV_const (c : QStar) : sumV b (fun _ => c) = (𝟙 + natCast b) * c := by
  show c + sumC b (fun _ => c) = _
  rw [sumC_const, right_distrib, one_mul]

theorem sumV_uDZ_zero : 𝟙 + -((𝟙 + natCast b) * sInv b) = 𝟘 := by
  rw [pivot_mul_sInv, add_neg_cancel]

theorem uDZ_doubleZero : DoubleZero (uDZ b) :=
  ⟨fun u => by
    show sumV b (fun w => dV w u + -sInv b) = 𝟘
    rw [sumV_sub, sumV_congr (fun w => (dV_symm w u).trans (mul_one _).symm), sumV_dV, sumV_const]
    exact sumV_uDZ_zero,
   fun w => by
    show sumV b (fun u => dV w u + -sInv b) = 𝟘
    rw [sumV_sub, sumV_congr (fun u => (mul_one (dV w u)).symm), sumV_dV, sumV_const]
    exact sumV_uDZ_zero⟩

theorem uDZ_mul {X : Op b} (hX : DoubleZero X) : opMul (uDZ b) X = X :=
  funext fun u => funext fun w => by
    show sumV b (fun x => (dV x u + -sInv b) * X x w) = X u w
    rw [sumV_congr (fun x => by rw [right_distrib, neg_mul, dV_symm]), sumV_sub, sumV_dV, sumV_mul_left,
      hX.2 w, mul_zero, neg_zero, add_zero]

theorem mul_uDZ {X : Op b} (hX : DoubleZero X) : opMul X (uDZ b) = X :=
  funext fun u => funext fun w => by
    show sumV b (fun x => X u x * (dV w x + -sInv b)) = X u w
    rw [sumV_congr (fun x => by rw [left_distrib, mul_neg, mul_comm, mul_comm (X u x)]), sumV_sub, sumV_dV,
      sumV_mul_left, hX.1 u, mul_zero, neg_zero, add_zero]

theorem comp_uDZ : comp (uDZ b) = gInv b :=
  funext fun i => funext fun j => by
    show dV (LV.leaf j) (LV.leaf i) + -sInv b = _
    rw [dV_leaf_leaf]
    rfl

/-- The unit is not the ordinary identity (its center-center entry is `1 − s ≠ 1`). -/
theorem uDZ_ne_id : uDZ b LV.center LV.center ≠ idV b LV.center LV.center := fun h => by
  have h' : dV (LV.center : LV b) LV.center + -sInv b = dV LV.center LV.center + 𝟘 := h.trans (add_zero _).symm
  have h2 : -sInv b = 𝟘 := add_left_cancel h'
  apply sInv_ne_zero b
  rw [← neg_neg (sInv b), h2, neg_zero]

/-! ## Negative control: `comp` is not an ordinary Lie homomorphism -/

theorem comp_rI (i : Child b) (k l : Child b) : comp (rI i) k l = delta i 𝟙 k * delta i 𝟙 l := by
  show rI i (LV.leaf k) (LV.leaf l) = _
  rw [rI_eq, eIJ_leaf_leaf]

theorem fl_c_diag : polyCheck ((vv i0 * vv i1) * (vv i2 * vv i3)) ((vv i0 * vv i3) * (vv i1 * vv i2)) = true := by
  decide +kernel

/-- The ordinary product of the (diagonal) leaf blocks of two distinct singleton responses vanishes. -/
theorem mulC_comp_rI {i j : Child b} (h : i ≠ j) : mulC (comp (rI i)) (comp (rI j)) = zeroCO :=
  funext fun k => funext fun l => by
    show sumC b (fun m => comp (rI i) k m * comp (rI j) m l) = 𝟘
    rw [sumC_congr (g := fun m => (delta i 𝟙 k * delta j 𝟙 l) * (delta i 𝟙 m * delta j 𝟙 m)) (fun m => by
      rw [comp_rI, comp_rI]
      exact polyCheck_sound (lookup [delta i 𝟙 k, delta i 𝟙 m, delta j 𝟙 m, delta j 𝟙 l]) fl_c_diag),
      sumC_mul_left, sumC_delta_mul i (fun m => delta j 𝟙 m), delta_ne _ h, mul_zero]

theorem commC_comp_rI {i j : Child b} (h : i ≠ j) (k l : Child b) :
    commC (comp (rI i)) (comp (rI j)) k l = 𝟘 := by
  show mulC (comp (rI i)) (comp (rI j)) k l + -mulC (comp (rI j)) (comp (rI i)) k l = 𝟘
  rw [mulC_comp_rI h, mulC_comp_rI (fun e => h e.symm)]
  exact add_neg_cancel _

theorem comp_cIJ_entry {i j : Child b} (h : i ≠ j) : comp (comm (rI i) (rI j)) i j = 𝟙 := by
  show cIJ i j (LV.leaf i) (LV.leaf j) = 𝟙
  rw [cIJ_eq h, eIJ_leaf_leaf, eIJ_leaf_leaf, delta_self, delta_self, delta_ne _ h, zero_mul, neg_zero,
    add_zero, mul_one]

/-- **Negative control (every arity)**: for distinct children the ordinary commutator of the leaf
blocks of `R_i`, `R_j` vanishes, but the leaf block of `comm R_i R_j` does not; the transported
bracket gives the correct block. -/
theorem comp_not_hom {i j : Child b} (h : i ≠ j) :
    (∀ k l, commC (comp (rI i)) (comp (rI j)) k l = 𝟘) ∧
    comp (comm (rI i) (rI j)) i j ≠ 𝟘 ∧
    comp (comm (rI i) (rI j)) = starComm (comp (rI i)) (comp (rI j)) :=
  ⟨commC_comp_rI h, by rw [comp_cIJ_entry h]; exact one_ne_zero',
   comp_comm (respR_doubleZero _) (respR_doubleZero _)⟩

/-- **Negative control at `b = four`** with the existing `HistLie.ccommC`. -/
theorem comp_not_hom_four :
    (∀ k l, HistLie.ccommC (comp (respR (single q1))) (comp (respR (single q2))) k l = 𝟘) ∧
    comp (comm (respR (single q1)) (respR (single q2))) q1 q2 ≠ 𝟘 ∧
    LieGen RespFam (respR (single q1)) ∧ LieGen RespFam (respR (single q2)) :=
  ⟨(comp_not_hom (by decide : q1 ≠ q2)).1, (comp_not_hom (by decide : q1 ≠ q2)).2.1,
    rI_mem_respFam q1, rI_mem_respFam q2⟩

/-- The Task 38 historical operators are transported brackets of leaf blocks. -/
theorem histJ_starComm (i j : Child b) :
    histJ i j = starComm (comp (respR (pairSel i j))) (comp (respR (single i))) :=
  comp_comm (respR_doubleZero _) (respR_doubleZero _)

end FullLie
end LocalStar

end
