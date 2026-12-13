module

public import LocalStar.ResponseLie

@[expose] public section

/-!
# Task 39, Phase A — elementary edge responses and the explicit response-generated basis

**Carrier.**  The labelled root-retained star carrier `Op b = LV b → LV b → QStar` (one center and
`b` leaves), with the existing product `opMul`, commutator `comm = XY − YX`, `opAdd`, `opSmul`,
`opZero` and the existing inductively generated Lie algebra `LieGen`.  All statements of this module
are proved for **every** arity `b`; the classification target `b = four` is a specialisation (see
`ResponseFullLieClassification`).

**Elementary data.**  `incVec i = e_i − e_center` (existing).  The auxiliary operators
`eIJ i j u w = incVec i u * incVec j w` live on the *same* carrier `Op b`; they are not added to the
response family.  The existing pairing gives `⟨v_i, v_i⟩ = 1 + 1` and `⟨v_i, v_j⟩ = 1` for `i ≠ j`
(`pair_incVec_self`, `pair_incVec_ne`, derived from `gramCoord_eq`), and products of the `eIJ`
contract through this pairing (`opMul_eIJ`).

**Actual responses and iterated commutators.**  `rI i = respR (single i)` is the unit-edge
center-retained response of the singleton selection; `rI i = eIJ i i` (`respR_single`, through the
existing normal form `respR_outer`).  For `i ≠ j`, with the actual sign of `comm`:

* `cIJ i j = comm (rI i) (rI j) = E_ij − E_ji` (`cIJ_eq`);
* `dIJ i j = comm (rI i) (cIJ i j) = (1 + 1)(E_ij + E_ji − E_ii)` (`dIJ_eq`);
* `E_ij = ½(½ D_ij + R_i + C_ij)` and `E_ji = ½(½ D_ij + R_i − C_ij)` (`eIJ_recover`,
  `eJI_recover`), i.e. `E_ij = ¼ D_ij + ½ R_i + ½ C_ij`, `E_ji = ¼ D_ij + ½ R_i − ½ C_ij`, with the
  intrinsic inverse of the nonzero scalar `1 + 1` (`two_ne_zero'`).

Hence every `eIJ i j` lies in `LieGen S` for **any** family `S` containing the singleton responses
(`eIJ_mem`); in particular in `LieGen RespFam` (`eIJ_mem_respFam`).

**Leaf certificate and independence.**  `eIJ i j (leaf k) (leaf l) = δ_ik δ_jl`
(`eIJ_leaf_leaf`), so the leaf-leaf block of a combination `ecomb a = Σ_{i,j} a_ij E_ij` is `a`
(`ecomb_leaf_leaf`) and the `b²` operators `eIJ` are linearly independent over `QStar`
(`eIJ_independent`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace FullLie

open PolyId Zorn Origin

variable {b : TreeN}

/-! ## The auxiliary operators `E_ij` on the existing carrier -/

/-- `E_ij = v_i v_jᵀ` with `v_i = incVec i = e_i − e_center`. -/
def eIJ (i j : Child b) : Op b := fun u w => incVec i u * incVec j w

theorem eIJ_apply (i j : Child b) (u w : LV b) : eIJ i j u w = incVec i u * incVec j w := rfl

/-- **Leaf-leaf entry certificate** `E_ij(leaf k, leaf l) = δ_ik δ_jl`. -/
theorem eIJ_leaf_leaf (i j k l : Child b) :
    eIJ i j (LV.leaf k) (LV.leaf l) = delta i 𝟙 k * delta j 𝟙 l := by
  rw [eIJ_apply, incVec_leaf, incVec_leaf]

theorem eIJ_leaf_center (i j k : Child b) : eIJ i j (LV.leaf k) LV.center = -delta i 𝟙 k := by
  rw [eIJ_apply, incVec_leaf, incVec_center, mul_neg, mul_one]

theorem eIJ_center_leaf (i j l : Child b) : eIJ i j LV.center (LV.leaf l) = -delta j 𝟙 l := by
  rw [eIJ_apply, incVec_center, incVec_leaf, neg_mul, one_mul]

theorem eIJ_center_center (i j : Child b) : eIJ i j LV.center LV.center = 𝟙 := by
  rw [eIJ_apply, incVec_center, incVec_center, neg_mul_neg, one_mul]

/-! ## The incidence pairing (derived from the existing pairing `pair`) -/

theorem pair_incVec (i j : Child b) : pair (incVec i) (incVec j) = delta j 𝟙 i + 𝟙 :=
  gramCoord_eq i j

/-- `⟨v_i, v_i⟩ = 2`. -/
theorem pair_incVec_self (i : Child b) : pair (incVec i) (incVec i) = 𝟙 + 𝟙 := by
  rw [pair_incVec, delta_self]

/-- `⟨v_i, v_j⟩ = 1` for `i ≠ j`. -/
theorem pair_incVec_ne {i j : Child b} (h : i ≠ j) : pair (incVec i) (incVec j) = 𝟙 := by
  rw [pair_incVec, delta_ne _ h, zero_add]

theorem fl_c_m4 : polyCheck ((vv i0 * vv i1) * (vv i2 * vv i3)) ((vv i1 * vv i2) * (vv i0 * vv i3)) = true := by
  decide +kernel

/-- **Contraction rule** `E_ij E_kl = ⟨v_j, v_k⟩ E_il` for the existing product `opMul`. -/
theorem opMul_eIJ (i j k l : Child b) (u w : LV b) :
    opMul (eIJ i j) (eIJ k l) u w = pair (incVec j) (incVec k) * eIJ i l u w := by
  show sumV b (fun x => (incVec i u * incVec j x) * (incVec k x * incVec l w)) =
    sumV b (fun x => incVec j x * incVec k x) * (incVec i u * incVec l w)
  rw [← sumV_mul_right]
  exact sumV_congr fun x => polyCheck_sound (lookup [incVec i u, incVec j x, incVec k x, incVec l w]) fl_c_m4

/-! ## The singleton responses -/

theorem ind_single (i l : Child b) : ind (K := QStar) (single i l) = delta i 𝟙 l := by
  unfold single delta
  cases Child.decEq l i <;> rfl

/-- The actual singleton center-retained response `R_i = respR (single i)`. -/
def rI (i : Child b) : Op b := respR (single i)

/-- **`R_i = v_i v_iᵀ = E_ii`**, via the existing normal form `respR_outer`. -/
theorem respR_single (i : Child b) : respR (single i) = eIJ i i := by
  funext u w
  rw [respR_outer, sumC_congr (g := fun l => delta i 𝟙 l * (incVec l u * incVec l w))
    (fun l => by rw [ind_single]), sumC_delta_mul]
  rfl

theorem rI_eq (i : Child b) : rI i = eIJ i i := respR_single i

/-- The first commutators `C_ij = [R_i, R_j]`. -/
def cIJ (i j : Child b) : Op b := comm (rI i) (rI j)

/-- The second commutators `D_ij = [R_i, C_ij] = [R_i, [R_i, R_j]]`. -/
def dIJ (i j : Child b) : Op b := comm (rI i) (cIJ i j)

/-- **`C_ij = E_ij − E_ji`** (`i ≠ j`). -/
theorem cIJ_eq {i j : Child b} (h : i ≠ j) (u w : LV b) : cIJ i j u w = eIJ i j u w + -eIJ j i u w := by
  show opMul (rI i) (rI j) u w + -opMul (rI j) (rI i) u w = _
  rw [rI_eq, rI_eq, opMul_eIJ, opMul_eIJ, pair_incVec_ne h, pair_incVec_ne (fun e => h e.symm), one_mul,
    one_mul]

theorem cIJ_eq_opSub {i j : Child b} (h : i ≠ j) : cIJ i j = opSub (eIJ i j) (eIJ j i) :=
  funext fun u => funext fun w => cIJ_eq h u w

theorem fl_c_D : polyCheck ((((PE.one + PE.one) * vv i0) + -(PE.one * vv i1)) +
      -((PE.one * vv i1) + -((PE.one + PE.one) * vv i2)))
    ((PE.one + PE.one) * (vv i0 + vv i2 + -vv i1)) = true := by
  decide +kernel

/-- **`D_ij = 2(E_ij + E_ji) − 2E_ii`** (`i ≠ j`), written `(1 + 1)(E_ij + E_ji − E_ii)`. -/
theorem dIJ_eq {i j : Child b} (h : i ≠ j) (u w : LV b) :
    dIJ i j u w = (𝟙 + 𝟙) * (eIJ i j u w + eIJ j i u w + -eIJ i i u w) := by
  show opMul (rI i) (cIJ i j) u w + -opMul (cIJ i j) (rI i) u w = _
  rw [cIJ_eq_opSub h, rI_eq, opMul_sub_right, opMul_sub_left, opMul_eIJ, opMul_eIJ, opMul_eIJ, opMul_eIJ,
    pair_incVec_self, pair_incVec_ne h, pair_incVec_ne (fun e => h e.symm)]
  exact polyCheck_sound (lookup [eIJ i j u w, eIJ i i u w, eIJ j i u w]) fl_c_D

/-! ## Recovering every `E_ij` from responses and their brackets -/

/-- The scalar `½ = (1 + 1)⁻¹` (the divisor `1 + 1` is nonzero: `two_ne_zero'`). -/
def half : QStar := inv (𝟙 + 𝟙)

theorem half_two (x : QStar) : half * ((𝟙 + 𝟙) * x) = x := inv_mul_mul_self two_ne_zero'

theorem fl_c_rec1 : polyCheck ((vv i0 + vv i2 + -vv i1) + (vv i1 + (vv i0 + -vv i2)))
    ((PE.one + PE.one) * vv i0) = true := by decide +kernel

theorem fl_c_rec2 : polyCheck ((vv i0 + vv i2 + -vv i1) + (vv i1 + (-PE.one) * (vv i0 + -vv i2)))
    ((PE.one + PE.one) * vv i2) = true := by decide +kernel

/-- **`E_ij = ½(½ D_ij + R_i + C_ij)`** (`= ¼ D_ij + ½ R_i + ½ C_ij`), `i ≠ j`. -/
theorem eIJ_recover {i j : Child b} (h : i ≠ j) :
    eIJ i j = opSmul half (opAdd (opSmul half (dIJ i j)) (opAdd (rI i) (cIJ i j))) := by
  funext u w
  show _ = half * (half * dIJ i j u w + (rI i u w + cIJ i j u w))
  rw [dIJ_eq h, cIJ_eq h, rI_eq, half_two]
  exact (half_two _).symm.trans (congrArg (fun t => half * t)
    (polyCheck_sound (lookup [eIJ i j u w, eIJ i i u w, eIJ j i u w]) fl_c_rec1).symm)

/-- **`E_ji = ½(½ D_ij + R_i − C_ij)`** (`= ¼ D_ij + ½ R_i − ½ C_ij`), `i ≠ j`. -/
theorem eJI_recover {i j : Child b} (h : i ≠ j) :
    eIJ j i = opSmul half (opAdd (opSmul half (dIJ i j)) (opAdd (rI i) (opSmul (-𝟙) (cIJ i j)))) := by
  funext u w
  show _ = half * (half * dIJ i j u w + (rI i u w + -𝟙 * cIJ i j u w))
  rw [dIJ_eq h, cIJ_eq h, rI_eq, half_two]
  exact (half_two _).symm.trans (congrArg (fun t => half * t)
    (polyCheck_sound (lookup [eIJ i j u w, eIJ i i u w, eIJ j i u w]) fl_c_rec2).symm)

/-! ## Membership in the generated Lie algebra -/

/-- The singleton responses belong to the actual response family. -/
theorem respFam_rI (i : Child b) : RespFam (rI i) := ⟨single i, Or.inl rfl⟩

theorem rI_mem {S : Op b → Prop} (hS : ∀ i, S (rI i)) (i : Child b) : LieGen S (rI i) :=
  LieGen.base (hS i)

theorem cIJ_mem {S : Op b → Prop} (hS : ∀ i, S (rI i)) (i j : Child b) : LieGen S (cIJ i j) :=
  LieGen.br (rI_mem hS i) (rI_mem hS j)

theorem dIJ_mem {S : Op b → Prop} (hS : ∀ i, S (rI i)) (i j : Child b) : LieGen S (dIJ i j) :=
  LieGen.br (rI_mem hS i) (cIJ_mem hS i j)

/-- **Every `E_ij` lies in the Lie algebra generated by any family containing the singleton
responses** (only the constructors of `LieGen` are used). -/
theorem eIJ_mem {S : Op b → Prop} (hS : ∀ i, S (rI i)) (i j : Child b) : LieGen S (eIJ i j) := by
  cases Child.decEq i j with
  | isTrue e =>
    rw [← e, ← rI_eq]
    exact rI_mem hS i
  | isFalse h =>
    rw [eIJ_recover h]
    exact LieGen.smul _ (LieGen.add (LieGen.smul _ (dIJ_mem hS i j)) (LieGen.add (rI_mem hS i) (cIJ_mem hS i j)))

/-- All `b²` operators `E_ij` lie in `LieGen RespFam`. -/
theorem eIJ_mem_respFam (i j : Child b) : LieGen RespFam (eIJ i j) := eIJ_mem respFam_rI i j

theorem rI_mem_respFam (i : Child b) : LieGen RespFam (rI i) := rI_mem respFam_rI i
theorem cIJ_mem_respFam (i j : Child b) : LieGen RespFam (cIJ i j) := cIJ_mem respFam_rI i j
theorem dIJ_mem_respFam (i j : Child b) : LieGen RespFam (dIJ i j) := dIJ_mem respFam_rI i j

/-! ## Combinations, the leaf certificate and linear independence -/

/-- The combination `Σ_{i,j} a_ij E_ij` (nested existing finite sums `sumC`). -/
def ecomb (a : Child b → Child b → QStar) : Op b :=
  fun u w => sumC b (fun i => sumC b (fun j => a i j * eIJ i j u w))

/-- `LieGen S` is closed under finite sums `sumC` of members. -/
theorem lieGen_sumC {S : Op b → Prop} : (c : TreeN) → (F : Child c → Op b) → (∀ i, LieGen S (F i)) →
    LieGen S (fun u w => sumC c (fun i => F i u w))
  | [], _, _ => LieGen.zero
  | d :: c, F, h => LieGen.add (lieGen_sumC c (fun i => F (Child.incl d i)) (fun _ => h _)) (h (Child.last d c))

/-- Every combination of the `E_ij` lies in `LieGen S`. -/
theorem ecomb_mem {S : Op b → Prop} (hS : ∀ i, S (rI i)) (a : Child b → Child b → QStar) :
    LieGen S (ecomb a) :=
  lieGen_sumC b (fun i => fun u w => sumC b (fun j => a i j * eIJ i j u w))
    (fun i => lieGen_sumC b (fun j => opSmul (a i j) (eIJ i j)) (fun j => LieGen.smul _ (eIJ_mem hS i j)))

/-- **Coordinates are read off the leaf-leaf block**: `(Σ a_ij E_ij)(leaf k, leaf l) = a_kl`. -/
theorem ecomb_leaf_leaf (a : Child b → Child b → QStar) (k l : Child b) :
    ecomb a (LV.leaf k) (LV.leaf l) = a k l := by
  show sumC b (fun i => sumC b (fun j => a i j * eIJ i j (LV.leaf k) (LV.leaf l))) = a k l
  have e : ∀ i, sumC b (fun j => a i j * eIJ i j (LV.leaf k) (LV.leaf l)) = a i l * delta i 𝟙 k := fun i => by
    rw [sumC_congr (g := fun j => (a i j * delta i 𝟙 k) * delta j 𝟙 l)
      (fun j => by rw [eIJ_leaf_leaf]; exact (mul_assoc _ _ _).symm), sumC_mul_delta' l (fun j => a i j * delta i 𝟙 k)]
  rw [sumC_congr e, sumC_mul_delta' k (fun i => a i l)]

theorem ecomb_leaf_center (a : Child b → Child b → QStar) (k : Child b) :
    ecomb a (LV.leaf k) LV.center = -sumC b (fun j => a k j) := by
  show sumC b (fun i => sumC b (fun j => a i j * eIJ i j (LV.leaf k) LV.center)) = _
  have e : ∀ i, sumC b (fun j => a i j * eIJ i j (LV.leaf k) LV.center) =
      -(sumC b (fun j => a i j) * delta i 𝟙 k) := fun i => by
    rw [sumC_congr (g := fun j => -(a i j * delta i 𝟙 k)) (fun j => by rw [eIJ_leaf_center, mul_neg]),
      sumC_neg, sumC_mul_right]
  rw [sumC_congr e, sumC_neg, sumC_mul_delta' k (fun i => sumC b (fun j => a i j))]

theorem ecomb_center_leaf (a : Child b → Child b → QStar) (l : Child b) :
    ecomb a LV.center (LV.leaf l) = -sumC b (fun i => a i l) := by
  show sumC b (fun i => sumC b (fun j => a i j * eIJ i j LV.center (LV.leaf l))) = _
  have e : ∀ i, sumC b (fun j => a i j * eIJ i j LV.center (LV.leaf l)) = -a i l := fun i => by
    rw [sumC_congr (g := fun j => -(a i j * delta j 𝟙 l)) (fun j => by rw [eIJ_center_leaf, mul_neg]),
      sumC_neg, sumC_mul_delta' l (fun j => a i j)]
  rw [sumC_congr e, sumC_neg]

theorem ecomb_center_center (a : Child b → Child b → QStar) :
    ecomb a LV.center LV.center = sumC b (fun i => sumC b (fun j => a i j)) := by
  show sumC b (fun i => sumC b (fun j => a i j * eIJ i j LV.center LV.center)) = _
  exact sumC_congr fun i => sumC_congr fun j => by rw [eIJ_center_center, mul_one]

/-- **Linear independence of the `b²` operators `E_ij` over `QStar`**: a combination vanishing at
every pair of five-vertex (generally `b + 1`-vertex) indices has all coefficients zero. -/
theorem eIJ_independent (a : Child b → Child b → QStar) (h : ∀ u w, ecomb a u w = 𝟘) (k l : Child b) :
    a k l = 𝟘 := by
  rw [← ecomb_leaf_leaf a k l]
  exact h _ _

/-- Coordinates in the `E_ij` system are unique. -/
theorem ecomb_injective {a a' : Child b → Child b → QStar} (h : ecomb a = ecomb a') : a = a' :=
  funext fun k => funext fun l => by rw [← ecomb_leaf_leaf a k l, h, ecomb_leaf_leaf]

end FullLie
end LocalStar

end
