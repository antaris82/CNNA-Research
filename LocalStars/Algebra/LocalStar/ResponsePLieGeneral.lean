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

end
