module

public import LocalStar.Resistance

@[expose] public section

/-!
# Operators on the labelled star carrier and the center-retained response `R_A`

`Op b := LV b → LV b → QStar` are the (zero-extended) operators on the common fully labelled
star carrier `LV b`.  Products `opMul` and commutators `comm X Y = XY − YX` use the finite sum
`sumV` and intrinsic `QStar` arithmetic only.

For a Boolean selection of retained children `A : Child b → Bool`, `respR A` is the
center-retained normal form
`R_A = Σ_{i∈A} (e_i − e_r)(e_i − e_r)ᵀ` (`respR_outer`).
Its properties: symmetry, zero row sums, the explicit action, positive semidefiniteness, the
exact kernel on the retained boundary `{r} ∪ A`, positive definiteness after grounding the
center, the exact range, and `R_∅ = 0`.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-- Operators (matrices) on the labelled star carrier. -/
abbrev Op (b : TreeN) : Type := LV b → LV b → QStar

/-- Matrix product, by the finite sum over the local carrier. -/
def opMul (X Y : Op b) : Op b := fun u w => sumV b (fun x => X u x * Y x w)

/-- The commutator `[X, Y] = XY − YX`. -/
def comm (X Y : Op b) : Op b := fun u w => opMul X Y u w + -opMul Y X u w

/-! ## Entrywise difference and its products (moved from `Wedge`, Task 13 import repair) -/

/-- The operator difference `X − Y` (entrywise). -/
def opSub (X Y : Op b) : Op b := fun x y => X x y + -Y x y

theorem opMul_sub_left (X Y Z : Op b) (u w : LV b) :
    opMul (opSub X Y) Z u w = opMul X Z u w + -opMul Y Z u w := by
  show sumV b (fun x => (X u x + -Y u x) * Z x w) = sumV b (fun x => X u x * Z x w) + -sumV b (fun x => Y u x * Z x w)
  rw [← sumV_sub]
  exact sumV_congr fun x => by rw [right_distrib, neg_mul]

theorem opMul_sub_right (X Y Z : Op b) (u w : LV b) :
    opMul Z (opSub X Y) u w = opMul Z X u w + -opMul Z Y u w := by
  show sumV b (fun x => Z u x * (X x w + -Y x w)) = sumV b (fun x => Z u x * X x w) + -sumV b (fun x => Z u x * Y x w)
  rw [← sumV_sub]
  exact sumV_congr fun x => by rw [left_distrib, mul_neg]


def IsSymm (X : Op b) : Prop := ∀ u w, X u w = X w u

def IsSkew (X : Op b) : Prop := ∀ u w, X u w = -X w u

def IsZeroOp (X : Op b) : Prop := ∀ u w, X u w = 𝟘

/-- The action of an operator on a potential. -/
def act (X : Op b) (f : LV b → QStar) : LV b → QStar := fun u => sumV b (fun w => X u w * f w)

theorem opMul_symm {X Y : Op b} (hX : IsSymm X) (hY : IsSymm Y) (u w : LV b) :
    opMul Y X u w = opMul X Y w u :=
  sumV_congr fun x => by rw [hY u x, hX x w, mul_comm]

/-- **The commutator of symmetric operators is skew-symmetric.** -/
theorem comm_skew {X Y : Op b} (hX : IsSymm X) (hY : IsSymm Y) : IsSkew (comm X Y) := by
  intro u w
  unfold comm
  rw [opMul_symm hX hY u w, opMul_symm hY hX u w, neg_sub_eq]

/-- Reversing the order negates the commutator. -/
theorem comm_antisymm (X Y : Op b) (u w : LV b) : comm Y X u w = -comm X Y u w :=
  (neg_sub_eq _ _).symm

theorem comm_self (X : Op b) : IsZeroOp (comm X X) := fun _ _ => add_neg_cancel _

theorem isZeroOp_comm_iff (X Y : Op b) :
    IsZeroOp (comm X Y) ↔ ∀ u w, opMul X Y u w = opMul Y X u w :=
  ⟨fun h u w => (sub_eq_zero_iff _ _).mp (h u w), fun h u w => (sub_eq_zero_iff _ _).mpr (h u w)⟩

theorem isZeroOp_comm_swap (X Y : Op b) : IsZeroOp (comm X Y) ↔ IsZeroOp (comm Y X) := by
  constructor
  · intro h u w
    rw [comm_antisymm, h u w, neg_zero]
  · intro h u w
    rw [comm_antisymm, h u w, neg_zero]

theorem comm_zero_left {X Y : Op b} (hX : IsZeroOp X) : IsZeroOp (comm X Y) := by
  intro u w
  have h1 : ∀ x, X u x * Y x w = 𝟘 := fun x => by rw [hX u x, zero_mul]
  have h2 : ∀ x, Y u x * X x w = 𝟘 := fun x => by rw [hX x w, mul_zero]
  show sumV b (fun x => X u x * Y x w) + -sumV b (fun x => Y u x * X x w) = 𝟘
  rw [sumV_eq_zero h1, sumV_eq_zero h2, add_neg_cancel]

theorem comm_zero_right {X Y : Op b} (hY : IsZeroOp Y) : IsZeroOp (comm X Y) :=
  (isZeroOp_comm_swap Y X).mp (comm_zero_left hY)

/-! ## Incidence vectors -/

theorem incVec_center (c : Child b) : incVec c LV.center = -𝟙 := (inj_leaf_center c).1

theorem incVec_leaf (c i : Child b) : incVec c (LV.leaf i) = delta c 𝟙 i := by
  unfold incVec inj
  rw [dV_leaf_leaf, dV_center_leaf, sub_zero']

/-! ## The center-retained response `R_A` -/

/-- The center-retained normal form (entries). -/
def respR (A : Child b → Bool) : Op b
  | LV.center, LV.center => card b A
  | LV.center, LV.leaf j => -ind (A j)
  | LV.leaf i, LV.center => -ind (A i)
  | LV.leaf i, LV.leaf j => ind (A i) * delta j 𝟙 i

theorem ind_delta_symm (A : Child b → Bool) (i j : Child b) :
    ind (K := QStar) (A i) * delta j 𝟙 i = ind (A j) * delta i 𝟙 j :=
  match Child.decEq i j with
  | isTrue h => by rw [h]
  | isFalse h => by rw [delta_ne _ h, delta_ne _ (fun e => h e.symm), mul_zero, mul_zero]

theorem respR_symm (A : Child b → Bool) : IsSymm (respR A) := by
  intro u w
  cases u with
  | center => cases w <;> rfl
  | leaf i =>
    cases w with
    | center => rfl
    | leaf j => exact ind_delta_symm A i j

/-- **Normal form** `R_A = Σ_{i∈A} (e_i − e_r)(e_i − e_r)ᵀ`; unretained leaves contribute
nothing. -/
theorem respR_outer (A : Child b → Bool) (u w : LV b) :
    respR A u w = sumC b (fun i => ind (A i) * (incVec i u * incVec i w)) := by
  cases u with
  | center =>
    cases w with
    | center =>
      show card b A = _
      rw [card_eq_sum]
      refine sumC_congr fun i => ?_
      rw [incVec_center, neg_mul_neg, one_mul, mul_one]
    | leaf j =>
      show -ind (A j) = _
      rw [sumC_congr (g := fun i => -(ind (A i) * delta i 𝟙 j)) (fun i => by
        rw [incVec_center, incVec_leaf, neg_mul, one_mul, mul_neg]), sumC_neg, sumC_mul_delta']
  | leaf i =>
    cases w with
    | center =>
      show -ind (A i) = _
      rw [sumC_congr (g := fun l => -(ind (A l) * delta l 𝟙 i)) (fun l => by
        rw [incVec_center, incVec_leaf, mul_neg, mul_one, mul_neg]), sumC_neg, sumC_mul_delta']
    | leaf j =>
      show ind (A i) * delta j 𝟙 i = _
      rw [sumC_congr (g := fun l => (ind (A l) * delta l 𝟙 i) * delta l 𝟙 j) (fun l => by
        rw [incVec_leaf, incVec_leaf, ← mul_assoc]), sumC_mul_delta' j (fun l => ind (A l) * delta l 𝟙 i),
        ind_delta_symm, delta_comm]

theorem act_respR_center (A : Child b → Bool) (f : LV b → QStar) :
    act (respR A) f LV.center =
      -(sumC b (fun j => ind (A j) * (f (LV.leaf j) + -f LV.center))) := by
  show card b A * f LV.center + sumC b (fun j => -ind (A j) * f (LV.leaf j)) = _
  rw [sumC_congr (fun j => mul_sub (ind (A j)) (f (LV.leaf j)) (f LV.center)), sumC_sub,
    sumC_mul_right, ← card_eq_sum (K := QStar) b A, neg_sub_eq,
    sumC_congr (fun j => neg_mul (ind (A j)) (f (LV.leaf j))), sumC_neg]

theorem act_respR_leaf (A : Child b → Bool) (f : LV b → QStar) (i : Child b) :
    act (respR A) f (LV.leaf i) = ind (A i) * (f (LV.leaf i) + -f LV.center) := by
  show -ind (A i) * f LV.center + sumC b (fun j => ind (A i) * delta j 𝟙 i * f (LV.leaf j)) = _
  rw [sumC_congr (fun j => mul_assoc (ind (A i)) (delta j 𝟙 i) (f (LV.leaf j))), sumC_mul_left,
    sumC_delta_mul' i (fun j => f (LV.leaf j)), mul_sub, neg_mul, add_comm]

/-- Zero row sums. -/
theorem respR_row_sum (A : Child b → Bool) (u : LV b) : sumV b (fun w => respR A u w) = 𝟘 := by
  have e : sumV b (fun w => respR A u w) = act (respR A) (fun _ => 𝟙) u :=
    sumV_congr fun w => (mul_one _).symm
  rw [e]
  cases u with
  | center =>
    rw [act_respR_center]
    rw [sumC_congr (g := fun _ => 𝟘) (fun j => by rw [add_neg_cancel, mul_zero]), sumC_zero, neg_zero]
  | leaf i => rw [act_respR_leaf, add_neg_cancel, mul_zero]

/-- The quadratic form of `R_A`: `⟨f, R_A f⟩ = Σ_{j∈A} (f_j − f_r)²`. -/
theorem quad_respR (A : Child b → Bool) (f : LV b → QStar) :
    pair f (act (respR A) f) =
      sumC b (fun j => ind (A j) * ((f (LV.leaf j) + -f LV.center) * (f (LV.leaf j) + -f LV.center))) := by
  show f LV.center * act (respR A) f LV.center +
    sumC b (fun i => f (LV.leaf i) * act (respR A) f (LV.leaf i)) = _
  have hl : ∀ i, f (LV.leaf i) * act (respR A) f (LV.leaf i) =
      f (LV.leaf i) * (ind (A i) * (f (LV.leaf i) + -f LV.center)) := fun i => by
    rw [act_respR_leaf]
  rw [act_respR_center, sumC_congr hl]
  have e : ∀ j, ind (K := QStar) (A j) * ((f (LV.leaf j) + -f LV.center) * (f (LV.leaf j) + -f LV.center)) =
      f (LV.leaf j) * (ind (A j) * (f (LV.leaf j) + -f LV.center)) +
        -(f LV.center * (ind (A j) * (f (LV.leaf j) + -f LV.center))) := fun j => by
    rw [← sub_mul, mul_left_comm]
  rw [sumC_congr e, sumC_sub, sumC_mul_left, mul_neg, add_comm]

/-- **Positive semidefiniteness** of `R_A`. -/
theorem respR_psd (A : Child b → Bool) (f : LV b → QStar) : 𝟘 ≤ pair f (act (respR A) f) := by
  rw [quad_respR]
  exact sumC_nonneg b _ (fun j => mul_nonneg (ind_nonneg _) (mul_self_nonneg _))

/-- **Exact kernel on the retained boundary** `{r} ∪ A`: `R_A f = 0` iff `f` is constant on the
retained ports (absent leaves are unconstrained). -/
theorem respR_kernel (A : Child b → Bool) (f : LV b → QStar) :
    (∀ u, act (respR A) f u = 𝟘) ↔ ∀ i, A i = true → f (LV.leaf i) = f LV.center := by
  constructor
  · intro h i hi
    have h2 := h (LV.leaf i)
    rw [act_respR_leaf, hi, ind_true, one_mul] at h2
    exact (sub_eq_zero_iff _ _).mp h2
  · intro h
    have hz : ∀ j, ind (K := QStar) (A j) * (f (LV.leaf j) + -f LV.center) = 𝟘 := fun j => by
      cases hj : A j with
      | false => exact zero_mul _
      | true => rw [h j hj, add_neg_cancel, mul_zero]
    intro u
    cases u with
    | center => rw [act_respR_center, sumC_congr hz, sumC_zero, neg_zero]
    | leaf i => rw [act_respR_leaf, hz]

/-- **Grounded positive definiteness** of `R_A`: with the center grounded, every potential that
is nonzero at some retained leaf has positive response energy. -/
theorem respR_grounded_pos (A : Child b → Bool) (f : LV b → QStar) (hg : f LV.center = 𝟘)
    (hne : ∃ i, A i = true ∧ f (LV.leaf i) ≠ 𝟘) : 𝟘 < pair f (act (respR A) f) := by
  obtain ⟨i, hi, hf⟩ := hne
  rw [quad_respR]
  apply sumC_pos (fun j => mul_nonneg (ind_nonneg _) (mul_self_nonneg _)) i
  rw [hi, ind_true, one_mul, hg, sub_zero']
  exact fun e => hf (eq_zero_of_mul_self_eq_zero e)

/-- **Exact range** of `R_A`: the potentials supported on `{r} ∪ A` with zero total. -/
theorem respR_range (A : Child b → Bool) (g : LV b → QStar) :
    (∃ f, ∀ u, act (respR A) f u = g u) ↔
      (∀ i, A i = false → g (LV.leaf i) = 𝟘) ∧ sumV b g = 𝟘 := by
  constructor
  · intro ⟨f, hf⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [← hf, act_respR_leaf, hi, ind_false, zero_mul]
    · rw [← sumV_congr hf, sumV_eq, act_respR_center,
        sumC_congr (fun i => act_respR_leaf A f i)]
      exact neg_add_cancel _
  · intro ⟨hs, hz⟩
    refine ⟨groundedSolve g, fun u => ?_⟩
    have hl : ∀ j, ind (K := QStar) (A j) * (groundedSolve g (LV.leaf j) + -groundedSolve g LV.center) =
        g (LV.leaf j) := fun j => by
      show ind (A j) * (g (LV.leaf j) + -𝟘) = _
      rw [sub_zero']
      cases hj : A j with
      | false => rw [hs j hj, ind_false, zero_mul]
      | true => rw [ind_true, one_mul]
    cases u with
    | center =>
      rw [act_respR_center, sumC_congr hl]
      exact (add_eq_zero_iff_eq_neg hz).symm
    | leaf i => rw [act_respR_leaf, hl]

/-- Zero-extension: rows of absent ports vanish (trivially). -/
theorem respR_absent_row (A : Child b → Bool) {i : Child b} (hi : A i = false) (w : LV b) :
    respR A (LV.leaf i) w = 𝟘 := by
  cases w with
  | center =>
    show -ind (A i) = 𝟘
    rw [hi, ind_false, neg_zero]
  | leaf j =>
    show ind (A i) * delta j 𝟙 i = 𝟘
    rw [hi, ind_false, zero_mul]

/-- `A = ∅` gives the zero operator. -/
theorem respR_empty (A : Child b → Bool) (hA : ∀ i, A i = false) : IsZeroOp (respR A) := by
  have hc : card (K := QStar) b A = 𝟘 := by
    unfold card
    rw [(cnt_eq_zero_iff b A).mpr hA]
    rfl
  intro u w
  cases u with
  | center =>
    cases w with
    | center => exact hc
    | leaf j =>
      show -ind (A j) = 𝟘
      rw [hA j, ind_false, neg_zero]
  | leaf i => exact respR_absent_row A (hA i) w

end LocalStar
end
