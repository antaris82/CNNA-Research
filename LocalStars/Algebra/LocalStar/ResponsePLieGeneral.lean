module

public import LocalStar.ResponsePLieClassification

@[expose] public section

-- CL-69 part 1 (claim 56f83ae5805648bca43c68fe251b5f87): accepted candidate CompressionGeneral.lean, body verbatim (import line omitted), wrapped in the module header of the neighbouring LocalStar algebra files.

/-!
# CL-69, part 1: the general-arity full-to-P compression (P84)

On the actual star carrier `Op b` (`b` children, one center), with the existing center-eliminated
response `respP`, let `P = pFull b = respP (all children)`, `Q = I - P` and `C(X) = P X P`.
For every arity `b`:

* `pFull_idem`: `P² = P` (and `pFull_symm`: `P` symmetric).
* `compressG_idem`, `compressG_add`, `compressG_sub`: `C` is additive and idempotent.
* `compressG_mul`: `C(XY) = C(X) C(Y) + P X Q Y P` for all `X`, `Y`.
* `compressG_comm`: `C([X,Y]) = [C X, C Y] + (P X Q Y P - P Y Q X P)` for all `X`, `Y`.
* `rowZero_mul_qFull`: for row-zero `X`, `X Q = (X e_center) ρᵀ` with `ρ = (1, -1/b, …, -1/b)`.
* `compressG_comm_rank_two`: for row-zero `X`, `Y` the commutator defect is the difference of the two
  explicit outer products `(P X e_c)(ρᵀ Y P) - (P Y e_c)(ρᵀ X P)`, so it has rank at most two.
* `compressG_kernel_not_ideal`: for every child `c` of an arity `b ≠ 1`, the witnesses
  `X_c = a_c rᵀ`, `Y_c = r a_cᵀ` (`a_c = P e_c`, `r = b e_center - 1_children`) are two-sided
  zero-sum operators in `ker C`, while `C([X_c, Y_c])` has `(c,c)` entry `b (b+1) (1 - 1/b)² ≠ 0`.
* `compressG_four`: at `b = four`, `C` is the existing `PLie.compressFullToP`.

Not in this file: the general generation theorem `LieGen(respP) = PDoubleZero` and the
identification with `gl_(b-1)` (registered as a follow-up of CL-69).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLieG

variable {b : TreeN}

/-- The full center-eliminated response at arity `b`: all children retained. -/
def pFull (b : TreeN) : Op b := respP (fun _ : Child b => true)

/-- The identity operator on the star. -/
def idOp (b : TreeN) : Op b := fun u w => dV w u

/-- The complementary operator `Q = I - P`. -/
def qFull (b : TreeN) : Op b := opSub (idOp b) (pFull b)

/-- Full-to-P compression `C(X) = P X P` at arity `b`. -/
def compressG (X : Op b) : Op b := opMul (opMul (pFull b) X) (pFull b)

/-- The mixed term `P X Q Y P`. -/
def mixedG (X Y : Op b) : Op b := opMul (opMul (opMul (opMul (pFull b) X) (qFull b)) Y) (pFull b)

theorem pFull_symm : IsSymm (pFull b) := respP_symm _

theorem pFull_center_left (w : LV b) : pFull b LV.center w = 𝟘 := rfl

theorem pFull_center_right (u : LV b) : pFull b u LV.center = 𝟘 := by
  cases u <;> rfl

theorem pFull_col_sum (w : LV b) : sumV b (fun u => pFull b u w) = 𝟘 := by
  rw [sumV_congr (fun u => pFull_symm u w)]
  exact respP_row_sum _ w

theorem mul_idOp (X : Op b) : opMul X (idOp b) = X := by
  funext u w
  show sumV b (fun x => X u x * dV w x) = X u w
  rw [sumV_congr (fun x => mul_comm (X u x) (dV w x))]
  exact sumV_dV w (fun x => X u x)

theorem idOp_mul (X : Op b) : opMul (idOp b) X = X := by
  funext u w
  show sumV b (fun x => dV x u * X x w) = X u w
  rw [sumV_congr (fun x => congrArg (· * X x w) (dV_symm x u))]
  exact sumV_dV u (fun x => X x w)

/-- **`P` is idempotent** at every arity. -/
theorem pFull_idem : opMul (pFull b) (pFull b) = pFull b := by
  funext u w
  cases u with
  | center => exact sumV_eq_zero (fun _ => zero_mul _)
  | leaf i =>
    change act (pFull b) (fun x => pFull b x w) (LV.leaf i) = pFull b (LV.leaf i) w
    unfold pFull
    rw [act_respP_leaf, ind_true, one_mul]
    have hm : meanA (fun _ : Child b => true) (fun x => respP (fun _ : Child b => true) x w) = 𝟘 := by
      unfold meanA
      have hs := pFull_col_sum (b := b) w
      rw [sumV_eq, pFull_center_left, zero_add] at hs
      change inv (card b fun _ => true) * sumC b (fun j => ind true * pFull b (LV.leaf j) w) = 𝟘
      rw [sumC_congr (fun j => show ind (K := QStar) true * pFull b (LV.leaf j) w = pFull b (LV.leaf j) w from one_mul _), hs, mul_zero]
    rw [hm, neg_zero, add_zero]

theorem pFull_mul_left (Z : Op b) : opMul (pFull b) (opMul (pFull b) Z) = opMul (pFull b) Z := by
  rw [← Origin.opMul_assoc, pFull_idem]

theorem opMul_opAdd_left (X Y Z : Op b) : opMul (opAdd X Y) Z = opAdd (opMul X Z) (opMul Y Z) :=
  funext fun u => funext fun w => opMul_add_left X Y Z u w

theorem opMul_opAdd_right (X Y Z : Op b) : opMul Z (opAdd X Y) = opAdd (opMul Z X) (opMul Z Y) :=
  funext fun u => funext fun w => opMul_add_right X Y Z u w

theorem opMul_opSub_left (X Y Z : Op b) : opMul (opSub X Y) Z = opSub (opMul X Z) (opMul Y Z) :=
  funext fun u => funext fun w => opMul_sub_left X Y Z u w

theorem opMul_opSub_right (X Y Z : Op b) : opMul Z (opSub X Y) = opSub (opMul Z X) (opMul Z Y) :=
  funext fun u => funext fun w => opMul_sub_right X Y Z u w

theorem pFull_add_qFull : opAdd (pFull b) (qFull b) = idOp b := by
  funext u w
  change pFull b u w + (dV w u + -pFull b u w) = dV w u
  rw [add_left_comm, add_neg_cancel, add_zero]

/-- **Compression is idempotent** at every arity. -/
theorem compressG_idem (X : Op b) : compressG (compressG X) = compressG X := by
  unfold compressG
  simp only [Origin.opMul_assoc, pFull_idem, pFull_mul_left]

theorem compressG_add (X Y : Op b) : compressG (opAdd X Y) = opAdd (compressG X) (compressG Y) := by
  unfold compressG
  rw [opMul_opAdd_right, opMul_opAdd_left]

theorem compressG_sub (X Y : Op b) : compressG (opSub X Y) = opSub (compressG X) (compressG Y) := by
  unfold compressG
  rw [opMul_opSub_right, opMul_opSub_left]

/-- **Product defect** at every arity: `C(XY) = C(X) C(Y) + P X Q Y P`. -/
theorem compressG_mul (X Y : Op b) :
    compressG (opMul X Y) = opAdd (opMul (compressG X) (compressG Y)) (mixedG X Y) := by
  have hXY : opMul X Y = opAdd (opMul X (opMul (pFull b) Y)) (opMul X (opMul (qFull b) Y)) := by
    rw [← opMul_opAdd_right, ← opMul_opAdd_left, pFull_add_qFull, idOp_mul]
  rw [hXY, compressG_add]
  unfold compressG mixedG
  simp only [Origin.opMul_assoc, pFull_mul_left]

theorem comm_eq_opSub' (X Y : Op b) : comm X Y = opSub (opMul X Y) (opMul Y X) := rfl

/-- **Commutator defect** at every arity:
`C([X,Y]) = [C X, C Y] + (P X Q Y P - P Y Q X P)`, for all operators `X`, `Y`. -/
theorem compressG_comm (X Y : Op b) :
    compressG (comm X Y) = opAdd (comm (compressG X) (compressG Y)) (opSub (mixedG X Y) (mixedG Y X)) := by
  rw [comm_eq_opSub', compressG_sub, compressG_mul, compressG_mul]
  funext u w
  change (opMul (compressG X) (compressG Y) u w + mixedG X Y u w) +
      -(opMul (compressG Y) (compressG X) u w + mixedG Y X u w) =
    (opMul (compressG X) (compressG Y) u w + -opMul (compressG Y) (compressG X) u w) +
      (mixedG X Y u w + -mixedG Y X u w)
  rw [neg_add, add_add_add_comm]


/-! ## Rank-two form of the defect on row-zero operators -/

/-- Outer product `f gᵀ`. -/
def outerOp (f g : LV b → QStar) : Op b := fun u w => f u * g w

/-- Row vector times operator. -/
def vecMul (g : LV b → QStar) (Z : Op b) : LV b → QStar := fun w => sumV b (fun x => g x * Z x w)

/-- The complementary row vector `ρ`: `1` at the center, `-1/b` at every child. -/
def rhoVec (b : TreeN) : LV b → QStar
  | LV.center => 𝟙
  | LV.leaf _ => -inv (card b (fun _ : Child b => true))

theorem outerOp_mul (f g : LV b → QStar) (Z : Op b) :
    opMul (outerOp f g) Z = outerOp f (vecMul g Z) := by
  funext u w
  show sumV b (fun x => f u * g x * Z x w) = f u * sumV b (fun x => g x * Z x w)
  rw [← sumV_mul_left]
  exact sumV_congr fun x => mul_assoc _ _ _

theorem pFull_leaf_leaf (i j : Child b) :
    pFull b (LV.leaf i) (LV.leaf j) = delta j 𝟙 i + -inv (card b (fun _ : Child b => true)) := by
  show ind true * ind true * _ = _
  rw [ind_true, one_mul, one_mul]

/-- **`X Q` is rank one** for every row-zero `X`: `X Q = (X e_c) ρᵀ`. -/
theorem rowZero_mul_qFull {X : Op b} (hX : RowZero X) :
    opMul X (qFull b) = outerOp (fun u => X u LV.center) (rhoVec b) := by
  funext u w
  have e : opMul X (qFull b) u w = X u w + -opMul X (pFull b) u w := by
    show sumV b (fun x => X u x * (dV w x + -pFull b x w)) = _
    rw [sumV_congr (fun x => mul_sub (X u x) (dV w x) (pFull b x w)), sumV_sub]
    exact congrArg (· + -opMul X (pFull b) u w) (congrFun (congrFun (mul_idOp X) u) w)
  rw [e]
  cases w with
  | center =>
    have h0 : opMul X (pFull b) u LV.center = 𝟘 :=
      sumV_eq_zero fun x => by rw [pFull_center_right, mul_zero]
    rw [h0, neg_zero, add_zero]
    show X u LV.center = X u LV.center * 𝟙
    rw [mul_one]
  | leaf j =>
    have hr := hX u
    rw [sumV_eq] at hr
    have hp : opMul X (pFull b) u (LV.leaf j) =
        X u (LV.leaf j) + -(inv (card b (fun _ : Child b => true)) *
          sumC b (fun i => X u (LV.leaf i))) := by
      show X u LV.center * pFull b LV.center (LV.leaf j) +
          sumC b (fun i => X u (LV.leaf i) * pFull b (LV.leaf i) (LV.leaf j)) = _
      rw [pFull_center_left, mul_zero, zero_add,
        sumC_congr (fun i => by rw [pFull_leaf_leaf, mul_sub]), sumC_sub,
        sumC_mul_delta j (fun i => X u (LV.leaf i)),
        sumC_congr (fun i => mul_comm (X u (LV.leaf i)) _), sumC_mul_left]
    have hs : sumC b (fun i => X u (LV.leaf i)) = -X u LV.center := by
      have h : -X u LV.center + (X u LV.center + sumC b (fun i => X u (LV.leaf i))) =
          -X u LV.center + 𝟘 := by rw [hr]
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h
      exact h
    rw [hp, hs]
    show X u (LV.leaf j) + -(X u (LV.leaf j) + -(inv (card b fun _ : Child b => true) * -X u LV.center)) =
      X u LV.center * -inv (card b fun _ : Child b => true)
    rw [neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add, mul_neg, mul_neg, mul_comm]

theorem rowZero_pFull_mul {X : Op b} (hX : RowZero X) : RowZero (opMul (pFull b) X) := by
  intro u
  show sumV b (fun w => sumV b (fun x => pFull b u x * X x w)) = 𝟘
  rw [sumV_swap (fun w x => pFull b u x * X x w)]
  exact sumV_eq_zero fun x => by rw [sumV_mul_left, hX x, mul_zero]

/-- **Rank-one mixed term**: for row-zero `X`, `P X Q Y P = (P X e_c)(ρᵀ Y P)`. -/
theorem mixedG_rank_one {X : Op b} (hX : RowZero X) (Y : Op b) :
    mixedG X Y = outerOp (fun u => opMul (pFull b) X u LV.center)
      (vecMul (vecMul (rhoVec b) Y) (pFull b)) := by
  unfold mixedG
  rw [rowZero_mul_qFull (rowZero_pFull_mul hX), outerOp_mul, outerOp_mul]

/-- **Rank-two commutator defect** (CL-69, every arity): for row-zero `X`, `Y`,
`C([X,Y]) - [C X, C Y]` is the difference of two explicit outer products. -/
theorem compressG_comm_rank_two {X Y : Op b} (hX : RowZero X) (hY : RowZero Y) :
    compressG (comm X Y) = opAdd (comm (compressG X) (compressG Y))
      (opSub (outerOp (fun u => opMul (pFull b) X u LV.center) (vecMul (vecMul (rhoVec b) Y) (pFull b)))
        (outerOp (fun u => opMul (pFull b) Y u LV.center) (vecMul (vecMul (rhoVec b) X) (pFull b)))) := by
  rw [compressG_comm, mixedG_rank_one hX, mixedG_rank_one hY]

/-! ## Non-ideal kernel of compression for every arity `b ≥ 2` -/

/-- Column `c` of `P`: the projected child unit vector `a_c = P e_c`. -/
def aVec (c : Child b) : LV b → QStar := fun u => pFull b u (LV.leaf c)

/-- The center-versus-children vector `r = k e_center - 1_children`, `k = b`. -/
def rVec (b : TreeN) : LV b → QStar
  | LV.center => card b (fun _ : Child b => true)
  | LV.leaf _ => -𝟙

/-- The kernel witness `X_c = a_c rᵀ`. -/
def witnessX (c : Child b) : Op b := outerOp (aVec c) (rVec b)

/-- The kernel witness `Y_c = r a_cᵀ`. -/
def witnessY (c : Child b) : Op b := outerOp (rVec b) (aVec c)

theorem card_all : card (K := QStar) b (fun _ : Child b => true) = natCast b := by
  rw [card_eq_sum]
  exact sumC_one b

theorem sum_rVec : sumV b (rVec b) = 𝟘 := by
  show card b (fun _ : Child b => true) + sumC b (fun _ => -𝟙) = 𝟘
  rw [sumC_neg, sumC_one, card_all, add_neg_cancel]

theorem sum_aVec (c : Child b) : sumV b (aVec c) = 𝟘 := pFull_col_sum (LV.leaf c)

theorem opMul_outerOp (Z : Op b) (f g : LV b → QStar) :
    opMul Z (outerOp f g) = outerOp (act Z f) g := by
  funext u w
  show sumV b (fun x => Z u x * (f x * g w)) = sumV b (fun x => Z u x * f x) * g w
  rw [← sumV_mul_right]
  exact sumV_congr fun x => (mul_assoc _ _ _).symm

theorem compressG_outerOp (f g : LV b → QStar) :
    compressG (outerOp f g) = outerOp (act (pFull b) f) (vecMul g (pFull b)) := by
  unfold compressG
  rw [opMul_outerOp, outerOp_mul]

theorem outerOp_zero_left (g : LV b → QStar) : outerOp (fun _ => 𝟘) g = opZero :=
  funext fun _ => funext fun _ => zero_mul _

theorem outerOp_zero_right (f : LV b → QStar) : outerOp f (fun _ => 𝟘) = opZero :=
  funext fun _ => funext fun _ => mul_zero _

theorem vecMul_rVec_pFull : vecMul (rVec b) (pFull b) = fun _ => 𝟘 := by
  funext w
  show card b (fun _ : Child b => true) * pFull b LV.center w +
    sumC b (fun i => -𝟙 * pFull b (LV.leaf i) w) = 𝟘
  have hs := pFull_col_sum (b := b) w
  rw [sumV_eq, pFull_center_left, zero_add] at hs
  rw [pFull_center_left, mul_zero, zero_add,
    sumC_congr (fun i => show -𝟙 * pFull b (LV.leaf i) w = -pFull b (LV.leaf i) w by
      rw [neg_mul, one_mul]), sumC_neg, hs, neg_zero]

theorem act_pFull_rVec : act (pFull b) (rVec b) = fun _ => 𝟘 := by
  funext u
  have h := congrFun (vecMul_rVec_pFull (b := b)) u
  show sumV b (fun x => pFull b u x * rVec b x) = 𝟘
  rw [sumV_congr (fun x => by rw [pFull_symm u x, mul_comm])]
  exact h

theorem act_pFull_aVec (c : Child b) : act (pFull b) (aVec c) = aVec c := by
  funext u
  exact congrFun (congrFun (pFull_idem (b := b)) u) (LV.leaf c)

theorem vecMul_aVec_pFull (c : Child b) : vecMul (aVec c) (pFull b) = aVec c := by
  funext w
  show sumV b (fun x => pFull b x (LV.leaf c) * pFull b x w) = pFull b w (LV.leaf c)
  rw [sumV_congr (fun x => by rw [pFull_symm x (LV.leaf c)]), pFull_symm w (LV.leaf c)]
  exact congrFun (congrFun (pFull_idem (b := b)) (LV.leaf c)) w

theorem witnessX_doubleZero (c : Child b) : FullLie.DoubleZero (witnessX c) := by
  refine ⟨fun u => ?_, fun w => ?_⟩
  · show sumV b (fun w => aVec c u * rVec b w) = 𝟘
    rw [sumV_mul_left, sum_rVec, mul_zero]
  · show sumV b (fun u => aVec c u * rVec b w) = 𝟘
    rw [sumV_mul_right, sum_aVec, zero_mul]

theorem witnessY_doubleZero (c : Child b) : FullLie.DoubleZero (witnessY c) := by
  refine ⟨fun u => ?_, fun w => ?_⟩
  · show sumV b (fun w => rVec b u * aVec c w) = 𝟘
    rw [sumV_mul_left, sum_aVec, mul_zero]
  · show sumV b (fun u => rVec b u * aVec c w) = 𝟘
    rw [sumV_mul_right, sum_rVec, zero_mul]

theorem compressG_witnessX (c : Child b) : compressG (witnessX c) = opZero := by
  unfold witnessX
  rw [compressG_outerOp, vecMul_rVec_pFull, outerOp_zero_right]

theorem compressG_witnessY (c : Child b) : compressG (witnessY c) = opZero := by
  unfold witnessY
  rw [compressG_outerOp, act_pFull_rVec, outerOp_zero_left]

theorem vecMul_outerOp (g f h : LV b → QStar) :
    vecMul g (outerOp f h) = fun w => sumV b (fun x => g x * f x) * h w := by
  funext w
  show sumV b (fun x => g x * (f x * h w)) = _
  rw [← sumV_mul_right]
  exact sumV_congr fun x => (mul_assoc _ _ _).symm

/-- The compressed bracket of the two kernel witnesses, exactly. -/
theorem compressG_comm_witness (c : Child b) :
    compressG (comm (witnessX c) (witnessY c)) =
      outerOp (aVec c) (fun w => sumV b (fun x => rVec b x * rVec b x) * aVec c w) := by
  rw [comm_eq_opSub', compressG_sub]
  unfold witnessX witnessY
  rw [outerOp_mul, outerOp_mul, vecMul_outerOp, vecMul_outerOp, compressG_outerOp, compressG_outerOp, act_pFull_aVec,
    act_pFull_rVec, outerOp_zero_left]
  have hv : vecMul (fun w => sumV b (fun x => rVec b x * rVec b x) * aVec c w) (pFull b) =
      fun w => sumV b (fun x => rVec b x * rVec b x) * aVec c w := by
    funext w
    show sumV b (fun x => (sumV b (fun y => rVec b y * rVec b y) * aVec c x) * pFull b x w) = _
    rw [sumV_congr (fun x => mul_assoc _ _ _), sumV_mul_left]
    exact congrArg (sumV b (fun y => rVec b y * rVec b y) * ·) (congrFun (vecMul_aVec_pFull c) w)
  rw [hv]
  funext u w
  show _ + -𝟘 = _
  rw [neg_zero, add_zero]

theorem rVec_norm :
    sumV b (fun x => rVec b x * rVec b x) = natCast b * (𝟙 + natCast b) := by
  show card b (fun _ : Child b => true) * card b (fun _ : Child b => true) +
    sumC b (fun _ => -𝟙 * -𝟙) = _
  rw [sumC_congr (fun _ => show (-𝟙 * -𝟙 : QStar) = 𝟙 by rw [neg_mul_neg, one_mul]), sumC_one,
    card_all, left_distrib, mul_one, add_comm]

theorem aVec_self (c : Child b) :
    aVec c (LV.leaf c) = 𝟙 + -inv (natCast (K := QStar) b) := by
  show pFull b (LV.leaf c) (LV.leaf c) = _
  rw [pFull_leaf_leaf, card_all, delta_self]

/-- **Non-ideal kernel of the compression (CL-69, every arity `b ≥ 2`).**  For any child `c` of an
arity `b ≠ 1`, the witnesses `X_c = a_c rᵀ` and `Y_c = r a_cᵀ` lie in the two-sided zero-sum carrier
and in the kernel of `C`, but the compression of their commutator has nonzero `(c,c)` entry
`b (b + 1) (1 - 1/b)²`; so `ker C ∩ DoubleZero` is not a Lie ideal. -/
theorem compressG_kernel_not_ideal (c : Child b) (hb : b ≠ TreeN.one) :
    FullLie.DoubleZero (witnessX c) ∧ FullLie.DoubleZero (witnessY c) ∧
      compressG (witnessX c) = opZero ∧ compressG (witnessY c) = opZero ∧
      compressG (comm (witnessX c) (witnessY c)) (LV.leaf c) (LV.leaf c) ≠ 𝟘 := by
  refine ⟨witnessX_doubleZero c, witnessY_doubleZero c, compressG_witnessX c,
    compressG_witnessY c, ?_⟩
  rw [compressG_comm_witness, rVec_norm]
  show aVec c (LV.leaf c) * (natCast b * (𝟙 + natCast b) * aVec c (LV.leaf c)) ≠ 𝟘
  have hk : (natCast b : QStar) ≠ 𝟘 := by
    have h := card_ne_zero (K := QStar) (A := fun _ : Child b => true) (i := c) rfl
    rwa [card_all] at h
  have ha : aVec c (LV.leaf c) ≠ 𝟘 := by
    rw [aVec_self]
    intro h
    apply hb
    have h1 : inv (natCast (K := QStar) b) = 𝟙 := by
      have h2 : (𝟙 + -inv (natCast (K := QStar) b)) + inv (natCast b) = 𝟘 + inv (natCast b) := by
        rw [h]
      rwa [add_assoc, neg_add_cancel, add_zero, zero_add, eq_comm] at h2
    have h3 : (natCast (K := QStar) b) = natCast TreeN.one := by
      rw [natCast_one]
      calc (natCast b : QStar) = natCast b * 𝟙 := (mul_one _).symm
        _ = natCast b * inv (natCast b) := by rw [h1]
        _ = 𝟙 := mul_inv_cancel' hk
    exact natCast_injective h3
  exact mul_ne_zero' ha (mul_ne_zero' (mul_ne_zero' hk (FullLie.pivot_ne_zero' b)) ha)

/-! ## Agreement with the existing arity-four compression -/

/-- At `b = four` the general compression is the existing `compressFullToP`. -/
theorem compressG_four (X : Op four) : compressG X = PLie.compressFullToP X := by
  unfold compressG PLie.compressFullToP
  rw [Origin.opMul_assoc]
  rfl

end PLieG
end LocalStar

-- P84 remainder CR-claude-dc75dce9737f4b9d948b9a7593d026b8 (claim ff7f0c967a5e469a82b9fe9751d6fe15): accepted candidate GeneralGeneration.lean, body verbatim (import line omitted; LocalStar.ResponsePLieClassification is already imported), appended inside the public section.

/-!
# P84 remainder of CL-69: general generation and `gl_(b-1)` for the P-only algebra

For every inhabited arity `b = c :: bp` on the actual star carrier `Op b`:

* `tauV`/`tauInv`: the children of the `b`-star are the vertices of the `bp`-star (child zero is
  the center, the shifted child `j + 1` is leaf `j`); `sumC_tauV` reindexes the child sum.
* `phiR` (restriction to the children) and `psiE` (center-zero extension) are mutually inverse
  between center-zero operators on `Op b` and all of `Op bp` (`phiR_psiE`, `psiE_phiR`); `psiE` is
  a homomorphism for `opMul`, `comm`, `opAdd`, `opSmul`, `opZero`, and `phiR` is one on center-zero
  operators; they exchange the P-only carrier `PCarrier` with Task 39's `FullLie.DoubleZero`
  (`phiR_doubleZero`, `psiE_pCarrier`).
* `psiE_rI`: the extension of the `bp`-star singleton response `R_k` is twice the actual pair
  response `P_{k+1, 0}` of the `b`-star.
* `lieGen_PFamG_iff`: `LieGen PFamG X ↔ PCarrier X`, i.e. the Lie algebra generated by all
  center-eliminated responses is the P-only carrier (from the existing every-arity
  `FullLie.lieGen_singFam_iff`).
* `lieGen_PFamG_gl`: `glMap = FullLie.PhiZ ∘ phiR` is a product- and bracket-preserving linear
  bijection of that algebra onto `COp bp`, the `(b-1) × (b-1)` matrices with the ordinary matrix
  product and commutator, i.e. `gl_(b-1)(QStar)`, with inverse `glInv`.
* `lieGen_PFamG_four`: at `b = four` the family is the existing `PLie.PFam`.

At `b = 1` the statements hold with `gl_0 = 0`; `b = 0` (no child) is outside the hypothesis.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLieG

variable {c : UnitChild} {bp : TreeN}

/-- Relabelling of the vertices of the `bp`-star as the children of the `(c :: bp)`-star:
the center goes to child zero, leaf `j` to the shifted child `j + 1`. -/
def tauV (c : UnitChild) : LV bp → Child (c :: bp)
  | LV.center => Child.zeroC c bp
  | LV.leaf j => Child.shift c j

/-- Its inverse. -/
def tauInv (c : UnitChild) : Child (c :: bp) → LV bp
  | ⟨[], _⟩ => LV.center
  | ⟨_ :: k, h⟩ => LV.leaf ⟨k, by cases h with | succ_lt _ _ h' => exact h'⟩

theorem tauInv_tauV (v : LV bp) : tauInv c (tauV c v) = v := by
  cases v with
  | center => rfl
  | leaf j => rfl

theorem tauV_tauInv (i : Child (c :: bp)) : tauV c (tauInv c i) = i := by
  rcases i with ⟨_ | ⟨d, k⟩, h⟩
  · rfl
  · cases d; rfl

theorem sumC_tauV (f : Child (c :: bp) → QStar) :
    sumC (c :: bp) f = sumV bp (fun v => f (tauV c v)) := by
  rw [sumC_first]
  rfl

theorem sumC_tauInv (g : LV bp → QStar) :
    sumC (c :: bp) (fun i => g (tauInv c i)) = sumV bp g := by
  rw [sumC_tauV]
  exact sumV_congr fun v => by rw [tauInv_tauV]

/-- Restriction of a `(c :: bp)`-operator to the children, read on the `bp`-star. -/
def phiR (X : Op (c :: bp)) : Op bp := fun u w => X (LV.leaf (tauV c u)) (LV.leaf (tauV c w))

/-- Center-zero extension of a `bp`-operator to the `(c :: bp)`-star. -/
def psiE (Z : Op bp) : Op (c :: bp)
  | LV.leaf i, LV.leaf j => Z (tauInv c i) (tauInv c j)
  | LV.center, _ => 𝟘
  | LV.leaf _, LV.center => 𝟘

theorem psiE_center_left (Z : Op bp) (w : LV (c :: bp)) : psiE (c := c) Z LV.center w = 𝟘 := rfl

theorem psiE_center_right (Z : Op bp) (u : LV (c :: bp)) : psiE (c := c) Z u LV.center = 𝟘 := by
  cases u <;> rfl

theorem phiR_psiE (Z : Op bp) : phiR (psiE (c := c) Z) = Z := by
  funext u w
  show Z (tauInv c (tauV c u)) (tauInv c (tauV c w)) = Z u w
  rw [tauInv_tauV, tauInv_tauV]

theorem psiE_phiR {X : Op (c :: bp)} (hX : PLie.CenterZero X) : psiE (phiR X) = X := by
  funext u w
  cases u with
  | center => exact (hX.1 w).symm
  | leaf i =>
    cases w with
    | center => exact (hX.2 (LV.leaf i)).symm
    | leaf j =>
      show X (LV.leaf (tauV c (tauInv c i))) (LV.leaf (tauV c (tauInv c j))) = X (LV.leaf i) (LV.leaf j)
      rw [tauV_tauInv, tauV_tauInv]

theorem psiE_mul (Z W : Op bp) : psiE (c := c) (opMul Z W) = opMul (psiE Z) (psiE W) := by
  funext u w
  cases u with
  | center => exact (sumV_eq_zero fun _ => zero_mul _).symm
  | leaf i =>
    cases w with
    | center => exact (sumV_eq_zero fun x => by rw [psiE_center_right, mul_zero]).symm
    | leaf j =>
      show opMul Z W (tauInv c i) (tauInv c j) =
        psiE Z (LV.leaf i) LV.center * psiE W LV.center (LV.leaf j) +
          sumC (c :: bp) (fun k => Z (tauInv c i) (tauInv c k) * W (tauInv c k) (tauInv c j))
      rw [psiE_center_right, zero_mul, zero_add,
        sumC_tauInv (fun v => Z (tauInv c i) v * W v (tauInv c j))]
      rfl

theorem psiE_add (Z W : Op bp) : psiE (c := c) (opAdd Z W) = opAdd (psiE Z) (psiE W) := by
  funext u w
  cases u with
  | center => exact (add_zero _).symm
  | leaf i =>
    cases w with
    | center => exact (add_zero _).symm
    | leaf j => rfl

theorem psiE_smul (a : QStar) (Z : Op bp) : psiE (c := c) (opSmul a Z) = opSmul a (psiE Z) := by
  funext u w
  cases u with
  | center => exact (mul_zero _).symm
  | leaf i =>
    cases w with
    | center => exact (mul_zero _).symm
    | leaf j => rfl

theorem psiE_zero : psiE (c := c) (opZero : Op bp) = opZero := by
  funext u w
  cases u with
  | center => rfl
  | leaf i => cases w <;> rfl

theorem psiE_comm (Z W : Op bp) : psiE (c := c) (comm Z W) = comm (psiE Z) (psiE W) := by
  have hm := psiE_mul (c := c) Z W
  have hm' := psiE_mul (c := c) W Z
  funext u w
  cases u with
  | center =>
    show 𝟘 = opMul (psiE Z) (psiE W) LV.center w + -opMul (psiE W) (psiE Z) LV.center w
    rw [← hm, ← hm', psiE_center_left, psiE_center_left, neg_zero, add_zero]
  | leaf i =>
    cases w with
    | center =>
      show 𝟘 = opMul (psiE Z) (psiE W) (LV.leaf i) LV.center + -opMul (psiE W) (psiE Z) (LV.leaf i) LV.center
      rw [← hm, ← hm', psiE_center_right, psiE_center_right, neg_zero, add_zero]
    | leaf j =>
      show opMul Z W (tauInv c i) (tauInv c j) + -opMul W Z (tauInv c i) (tauInv c j) =
        opMul (psiE Z) (psiE W) (LV.leaf i) (LV.leaf j) + -opMul (psiE W) (psiE Z) (LV.leaf i) (LV.leaf j)
      rw [← hm, ← hm']
      rfl

/-- On center-zero operators the restriction is multiplicative. -/
theorem phiR_mul {X Y : Op (c :: bp)} (hX : PLie.CenterZero X) :
    phiR (opMul X Y) = opMul (phiR X) (phiR Y) := by
  funext u w
  show X (LV.leaf (tauV c u)) LV.center * Y LV.center (LV.leaf (tauV c w)) +
      sumC (c :: bp) (fun k => X (LV.leaf (tauV c u)) (LV.leaf k) * Y (LV.leaf k) (LV.leaf (tauV c w))) =
    opMul (phiR X) (phiR Y) u w
  rw [hX.2 (LV.leaf (tauV c u)), zero_mul, zero_add, sumC_tauV]
  rfl

theorem phiR_comm {X Y : Op (c :: bp)} (hX : PLie.CenterZero X) (hY : PLie.CenterZero Y) :
    phiR (comm X Y) = comm (phiR X) (phiR Y) := by
  funext u w
  show opMul X Y (LV.leaf (tauV c u)) (LV.leaf (tauV c w)) + -opMul Y X (LV.leaf (tauV c u)) (LV.leaf (tauV c w)) =
    opMul (phiR X) (phiR Y) u w + -opMul (phiR Y) (phiR X) u w
  rw [← phiR_mul hX, ← phiR_mul hY]
  rfl

theorem phiR_add (X Y : Op (c :: bp)) : phiR (opAdd X Y) = opAdd (phiR X) (phiR Y) := rfl

theorem phiR_smul (a : QStar) (X : Op (c :: bp)) : phiR (opSmul a X) = opSmul a (phiR X) := rfl

theorem phiR_doubleZero {X : Op (c :: bp)} (hX : PLie.PCarrier X) : FullLie.DoubleZero (phiR X) := by
  refine ⟨fun u => ?_, fun w => ?_⟩
  · have h := hX.1.1 (LV.leaf (tauV c u))
    rw [sumV_eq, hX.2.2 (LV.leaf (tauV c u)), zero_add, sumC_tauV] at h
    exact h
  · have h := hX.1.2 (LV.leaf (tauV c w))
    rw [sumV_eq, hX.2.1 (LV.leaf (tauV c w)), zero_add, sumC_tauV] at h
    exact h

theorem psiE_pCarrier {Z : Op bp} (hZ : FullLie.DoubleZero Z) : PLie.PCarrier (psiE (c := c) Z) := by
  refine ⟨⟨fun u => ?_, fun w => ?_⟩, fun w => rfl, fun u => psiE_center_right Z u⟩
  · cases u with
    | center => exact sumV_eq_zero fun _ => rfl
    | leaf i =>
      show psiE Z (LV.leaf i) LV.center + sumC (c :: bp) (fun k => Z (tauInv c i) (tauInv c k)) = 𝟘
      rw [psiE_center_right, zero_add, sumC_tauInv (fun v => Z (tauInv c i) v)]
      exact hZ.1 (tauInv c i)
  · cases w with
    | center => exact sumV_eq_zero fun u => psiE_center_right Z u
    | leaf j =>
      show psiE Z LV.center (LV.leaf j) + sumC (c :: bp) (fun k => Z (tauInv c k) (tauInv c j)) = 𝟘
      rw [psiE_center_left, zero_add, sumC_tauInv (fun v => Z v (tauInv c j))]
      exact hZ.2 (tauInv c j)

/-! ## The singleton generators go to pair responses -/

theorem delta_shift (k j : Child bp) :
    delta (K := QStar) (Child.shift c k) 𝟙 (Child.shift c j) = delta k 𝟙 j := by
  cases Child.decEq j k with
  | isTrue e => rw [e, delta_self, delta_self]
  | isFalse ne =>
    rw [delta_ne _ ne, delta_ne _ (fun e => ne (Child.shift_injective e))]

theorem incVec_tauInv (k : Child bp) (a : Child (c :: bp)) :
    incVec k (tauInv c a) = delta (Child.shift c k) 𝟙 a + -delta (Child.zeroC c bp) 𝟙 a := by
  rw [← tauV_tauInv (c := c) a, tauInv_tauV]
  cases tauInv c a with
  | center =>
    show incVec k LV.center = delta (Child.shift c k) 𝟙 (Child.zeroC c bp) + -delta (Child.zeroC c bp) 𝟙 (Child.zeroC c bp)
    rw [incVec_center, delta_ne _ (fun e => Child.shift_ne_zeroC c k e.symm), delta_self, zero_add]
  | leaf j =>
    show incVec k (LV.leaf j) = delta (Child.shift c k) 𝟙 (Child.shift c j) + -delta (Child.zeroC c bp) 𝟙 (Child.shift c j)
    rw [incVec_leaf, delta_shift, delta_ne _ (Child.shift_ne_zeroC c j), neg_zero, add_zero]

/-- **Singleton generators extend to pair responses**: the center-zero extension of the
`bp`-star singleton response `R_k` is twice the actual pair response `P_{k+1, 0}` of the
`(c :: bp)`-star. -/
theorem psiE_rI (k : Child bp) :
    psiE (c := c) (FullLie.rI k) = opSmul (𝟙 + 𝟙) (PLie.pP (Child.shift c k) (Child.zeroC c bp)) := by
  rw [PLie.pP_eq (fun e => Child.shift_ne_zeroC c k e)]
  funext u w
  cases u with
  | center =>
    show 𝟘 = (𝟙 + 𝟙) * (PLie.hf * (𝟘 * _))
    rw [zero_mul, mul_zero, mul_zero]
  | leaf a =>
    cases w with
    | center =>
      show 𝟘 = (𝟙 + 𝟙) * (PLie.hf * (_ * 𝟘))
      rw [mul_zero, mul_zero, mul_zero]
    | leaf a' =>
      show FullLie.rI k (tauInv c a) (tauInv c a') =
        (𝟙 + 𝟙) * (PLie.hf * ((delta (Child.shift c k) 𝟙 a + -delta (Child.zeroC c bp) 𝟙 a) *
          (delta (Child.shift c k) 𝟙 a' + -delta (Child.zeroC c bp) 𝟙 a')))
      rw [mul_left_comm, PLie.hf_mul_two, FullLie.rI, FullLie.respR_single, FullLie.eIJ_apply,
        incVec_tauInv, incVec_tauInv]

/-! ## Generation at every inhabited arity -/

/-- All center-eliminated responses at arity `b`. -/
def PFamG (X : Op b) : Prop := ∃ A : Child b → Bool, X = respP A

theorem lieGen_psiE {Z : Op bp} (h : LieGen FullLie.SingFam Z) : LieGen PFamG (psiE (c := c) Z) := by
  induction h with
  | base hs =>
    obtain ⟨k, rfl⟩ := hs
    rw [psiE_rI]
    exact LieGen.smul _ (LieGen.base ⟨_, rfl⟩)
  | zero => rw [psiE_zero]; exact LieGen.zero
  | add _ _ ihX ihY => rw [psiE_add]; exact LieGen.add ihX ihY
  | smul a _ ih => rw [psiE_smul]; exact LieGen.smul a ih
  | br _ _ ihX ihY => rw [psiE_comm]; exact LieGen.br ihX ihY

theorem lieGen_PFamG_pCarrier {b : TreeN} {X : Op b} (h : LieGen PFamG X) : PLie.PCarrier X := by
  induction h with
  | base hs => obtain ⟨A, rfl⟩ := hs; exact PLie.respP_pCarrier A
  | zero => exact PLie.pCarrier_zero
  | add _ _ ihX ihY => exact PLie.pCarrier_add ihX ihY
  | smul a _ ih => exact PLie.pCarrier_smul a ih
  | br _ _ ihX ihY => exact PLie.pCarrier_comm ihX ihY

/-- **General generation theorem (P84, every inhabited arity `b = c :: bp`).**  The Lie algebra
generated by all center-eliminated responses is exactly the P-only carrier: two-sided zero sums
and vanishing center row and column. -/
theorem lieGen_PFamG_iff (X : Op (c :: bp)) : LieGen PFamG X ↔ PLie.PCarrier X := by
  refine ⟨lieGen_PFamG_pCarrier, fun hX => ?_⟩
  rw [← psiE_phiR hX.2]
  exact lieGen_psiE ((FullLie.lieGen_singFam_iff _).mpr (phiR_doubleZero hX))

/-! ## Identification with `gl_(b-1)` -/

/-- The coordinate map onto `(b-1) × (b-1)` matrices (`b - 1 = bp`). -/
def glMap (X : Op (c :: bp)) : COp bp := FullLie.PhiZ (phiR X)

/-- Its inverse. -/
def glInv (A : COp bp) : Op (c :: bp) := psiE (FullLie.PsiZ A)

/-- **`Lie⟨P_A⟩ ≅ gl_(b-1)(QStar)` at every inhabited arity `b = c :: bp`.**  On the generated
algebra, `glMap` preserves the associative product and the commutator (ordinary matrix product
`mulC` and commutator `commC` of `bp × bp` matrices), is additive and linear, and `glInv` is a
two-sided inverse onto the generated algebra. -/
theorem lieGen_PFamG_gl :
    (∀ X Y : Op (c :: bp), LieGen PFamG X → LieGen PFamG Y →
      glMap (comm X Y) = FullLie.commC (glMap X) (glMap Y)) ∧
    (∀ X Y : Op (c :: bp), LieGen PFamG X → LieGen PFamG Y →
      glMap (opMul X Y) = FullLie.mulC (glMap X) (glMap Y)) ∧
    (∀ X Y : Op (c :: bp), glMap (opAdd X Y) = FullLie.addC (glMap X) (glMap Y)) ∧
    (∀ (a : QStar) (X : Op (c :: bp)), glMap (opSmul a X) = FullLie.smulC a (glMap X)) ∧
    (∀ A : COp bp, LieGen PFamG (glInv (c := c) A) ∧ glMap (glInv (c := c) A) = A) ∧
    (∀ X : Op (c :: bp), LieGen PFamG X → glInv (glMap X) = X) := by
  refine ⟨fun X Y hX hY => ?_, fun X Y hX hY => ?_, fun X Y => ?_, fun a X => ?_,
    fun A => ⟨?_, ?_⟩, fun X hX => ?_⟩
  · have pX := lieGen_PFamG_pCarrier hX
    have pY := lieGen_PFamG_pCarrier hY
    unfold glMap
    rw [phiR_comm pX.2 pY.2]
    exact FullLie.PhiZ_comm (phiR_doubleZero pX) (phiR_doubleZero pY)
  · have pX := lieGen_PFamG_pCarrier hX
    have pY := lieGen_PFamG_pCarrier hY
    unfold glMap
    rw [phiR_mul pX.2]
    exact FullLie.PhiZ_mul (phiR_doubleZero pX) (phiR_doubleZero pY)
  · exact FullLie.PhiZ_add _ _
  · exact FullLie.PhiZ_smul _ _
  · exact (lieGen_PFamG_iff _).mpr (psiE_pCarrier (FullLie.ecomb_doubleZero _))
  · unfold glMap glInv
    rw [phiR_psiE]
    exact FullLie.PhiZ_PsiZ A
  · have pX := lieGen_PFamG_pCarrier hX
    unfold glMap glInv
    rw [FullLie.PsiZ_PhiZ (phiR_doubleZero pX)]
    exact psiE_phiR pX.2

/-- At `b = four` the general family is the existing `PLie.PFam`. -/
theorem lieGen_PFamG_four (X : Op four) : LieGen PFamG X ↔ LieGen PLie.PFam X := Iff.rfl

end PLieG
end LocalStar

end
