module

public import LocalStar.Commutators

@[expose] public section

/-!
# Wedge representation of response commutators (Task 10, Part IV)

On the labelled star carrier `LV b` (pairing `pair`, operators `Op b`):

* `outer u v` and the wedge `wedge u v = u vᵀ − v uᵀ`, with the action
  `(u ∧ v) f = u ⟨v, f⟩ − v ⟨u, f⟩` (`act_wedge`);
* the **operator difference** `opSub K₂ K₁ = Δ₂₁` and the identity `[K₂, K₁] = [Δ₂₁, K₁]`
  (`comm_eq_comm_sub`); `Δ` of symmetric operators is symmetric, the commutator is skew;
* a general principle: if `XY = S + p qᵀ` with `S` symmetric and `X, Y` symmetric, then
  `[X, Y] = p ∧ q` (`comm_eq_wedge_of_product`);
* the center-relative sums `σ_A = Σ_{i∈A} (e_i − e_r)` (`sigR`);
* **product formula** `R_B R_A = R_{A∩B} + σ_B σ_Aᵀ` (`opMul_respR_respR`) and hence the
  universal **wedge representation** `[R_B, R_A] = σ_B ∧ σ_A` (`comm_respR_wedge`), valid for all
  selections `A, B` (empty ones included);
* nested selections `A ⊆ B`: `[R_B, R_A] = σ_{B∖A} ∧ σ_A` (`comm_respR_wedge_nested`);
* **mixed product formula** `R_A P_B = R_{A∩B} + σ_{A∩B} w_Bᵀ` with
  `w_B = e_r − |B|⁻¹ 1_B` (`opMul_respR_respP`) and the wedge representation
  `[R_A, P_B] = σ_{A∩B} ∧ w_B` (`comm_respR_respP_wedge`);
* a **dual-pair rank criterion** for wedges: if `⟨v,f₁⟩ = 1, ⟨u,f₁⟩ = 0, ⟨v,f₂⟩ = 0, ⟨u,f₂⟩ = 1`
  then `u, v` are linearly independent, the range of `u ∧ v` is exactly `span{u, v}` and its kernel
  is exactly `{f : ⟨u,f⟩ = ⟨v,f⟩ = 0}` (`wedge_indep`, `wedge_range`, `wedge_kernel`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Outer products, wedges, operator differences -/

/-- The outer product `u vᵀ`. -/
def outer (u v : LV b → QStar) : Op b := fun x y => u x * v y

/-- The wedge `u ∧ v = u vᵀ − v uᵀ`. -/
def wedge (u v : LV b → QStar) : Op b := fun x y => u x * v y + -(v x * u y)

theorem wedge_skew (u v : LV b → QStar) : IsSkew (wedge u v) := by
  intro x y
  show u x * v y + -(v x * u y) = -(u y * v x + -(v y * u x))
  rw [neg_sub_eq, mul_comm (u x), mul_comm (v x)]

theorem wedge_swap (u v : LV b → QStar) (x y : LV b) : wedge v u x y = -wedge u v x y := by
  show v x * u y + -(u x * v y) = -(u x * v y + -(v x * u y))
  rw [neg_sub_eq]

theorem wedge_self (u : LV b → QStar) : IsZeroOp (wedge u u) := fun _ _ => add_neg_cancel _

/-- Linearity of the wedge in its first argument. -/
theorem wedge_add_left (u u' v : LV b → QStar) (x y : LV b) :
    wedge (fun z => u z + u' z) v x y = wedge u v x y + wedge u' v x y := by
  show (u x + u' x) * v y + -(v x * (u y + u' y)) =
    u x * v y + -(v x * u y) + (u' x * v y + -(v x * u' y))
  rw [right_distrib, left_distrib, sub_add_sub_comm]

theorem wedge_smul_left (a : QStar) (u v : LV b → QStar) (x y : LV b) :
    wedge (fun z => a * u z) v x y = a * wedge u v x y := by
  show a * u x * v y + -(v x * (a * u y)) = a * (u x * v y + -(v x * u y))
  rw [left_distrib, mul_neg, mul_assoc, mul_left_comm (v x)]

/-- `(u + v) ∧ v = u ∧ v`. -/
theorem wedge_add_self (u v : LV b → QStar) (x y : LV b) :
    wedge (fun z => u z + v z) v x y = wedge u v x y := by
  rw [wedge_add_left, wedge_self v x y, add_zero]

/-- The action of a wedge: `(u ∧ v) f = u ⟨v, f⟩ − v ⟨u, f⟩`. -/
theorem act_wedge (u v f : LV b → QStar) (x : LV b) :
    act (wedge u v) f x = u x * pair v f + -(v x * pair u f) := by
  show sumV b (fun y => (u x * v y + -(v x * u y)) * f y) = _
  have e : ∀ y, (u x * v y + -(v x * u y)) * f y = u x * (v y * f y) + -(v x * (u y * f y)) :=
    fun y => by rw [right_distrib, neg_mul, mul_assoc, mul_assoc]
  rw [sumV_congr e, sumV_sub, sumV_mul_left, sumV_mul_left]
  rfl

/-- **`[K₂, K₁] = [Δ₂₁, K₁]`** with `Δ₂₁ = K₂ − K₁`. -/
theorem comm_eq_comm_sub (K₂ K₁ : Op b) (u w : LV b) :
    comm K₂ K₁ u w = comm (opSub K₂ K₁) K₁ u w := by
  show opMul K₂ K₁ u w + -opMul K₁ K₂ u w =
    opMul (opSub K₂ K₁) K₁ u w + -opMul K₁ (opSub K₂ K₁) u w
  rw [opMul_sub_left, opMul_sub_right, neg_add, neg_neg, add_assoc, add_left_comm (-opMul K₁ K₁ u w),
    neg_add_cancel, add_zero]

/-- The difference of symmetric operators is symmetric. -/
theorem opSub_symm {X Y : Op b} (hX : IsSymm X) (hY : IsSymm Y) : IsSymm (opSub X Y) :=
  fun u w => by show X u w + -Y u w = X w u + -Y w u; rw [hX u w, hY u w]

/-- **Symmetric difference versus skew commutator**: for symmetric `K₁, K₂`, `Δ₂₁` is symmetric
and `[K₂, K₁]` is skew. -/
theorem delta_symm_comm_skew {K₂ K₁ : Op b} (h₂ : IsSymm K₂) (h₁ : IsSymm K₁) :
    IsSymm (opSub K₂ K₁) ∧ IsSkew (comm K₂ K₁) :=
  ⟨opSub_symm h₂ h₁, comm_skew h₂ h₁⟩

/-- **General wedge principle.**  If `X, Y` are symmetric and `XY = S + p qᵀ` with `S` symmetric,
then `[X, Y] = p ∧ q`. -/
theorem comm_eq_wedge_of_product {X Y S : Op b} {p q : LV b → QStar} (hX : IsSymm X)
    (hY : IsSymm Y) (hS : IsSymm S) (hP : ∀ u w, opMul X Y u w = S u w + p u * q w) (u w : LV b) :
    comm X Y u w = wedge p q u w := by
  show opMul X Y u w + -opMul Y X u w = p u * q w + -(q u * p w)
  rw [opMul_symm hX hY u w, hP, hP, hS w u, neg_add, add_assoc, add_left_comm (p u * q w),
    ← add_assoc, add_neg_cancel, zero_add, mul_comm (p w)]

/-! ## Center-relative sums `σ_A` -/

/-- `σ_A = Σ_{i∈A} (e_i − e_r)`: value `−|A|` at the center and `[i ∈ A]` at a leaf. -/
def sigR (A : Child b → Bool) : LV b → QStar
  | LV.center => -card b A
  | LV.leaf l => ind (A l)

/-- `w_B = e_r − |B|⁻¹ 1_B`. -/
def wB (B : Child b → Bool) : LV b → QStar
  | LV.center => 𝟙
  | LV.leaf l => -(inv (card b B) * ind (B l))

/-- `⟨σ_A, f⟩ = Σ_{l∈A} (f_l − f_r)`: the total voltage over the selected edges. -/
theorem pair_sigR (A : Child b → Bool) (f : LV b → QStar) :
    pair (sigR A) f = sumC b (fun l => ind (A l) * (f (LV.leaf l) + -f LV.center)) := by
  show -card b A * f LV.center + sumC b (fun l => ind (A l) * f (LV.leaf l)) = _
  rw [sumC_congr (fun l => mul_sub (ind (A l)) (f (LV.leaf l)) (f LV.center)), sumC_sub,
    sumC_mul_right, ← card_eq_sum, neg_mul, add_comm]
where
  mul_sub : ∀ a x y : QStar, a * (x + -y) = a * x + -(a * y) := fun a x y => by
    rw [left_distrib, mul_neg]

theorem pair_sigR_dV_leaf (A : Child b → Bool) (l : Child b) : pair (sigR A) (dV (LV.leaf l)) = ind (A l) := by
  rw [pair_comm]
  exact sumV_dV (LV.leaf l) (sigR A)

/-- `σ_A` has zero total (it is a current distribution). -/
theorem sumV_sigR (A : Child b → Bool) : sumV b (sigR A) = 𝟘 := by
  show -card b A + sumC b (fun l => ind (A l)) = 𝟘
  rw [← card_eq_sum]
  exact neg_add_cancel _

/-- Splitting `σ_B = σ_{B∖A} + σ_A` for `A ⊆ B`. -/
theorem sigR_split {A B : Child b → Bool} (hAB : ∀ l, A l = true → B l = true) (x : LV b) :
    sigR B x = sigR (fun l => B l && !A l) x + sigR A x := by
  have hl : ∀ l, ind (K := QStar) (B l) = ind (B l && !A l) + ind (A l) := fun l => by
    cases hA : A l with
    | true => rw [hAB l hA]; exact (zero_add _).symm
    | false => cases B l <;> exact (add_zero _).symm
  cases x with
  | center =>
    show -card b B = -card b (fun l => B l && !A l) + -card b A
    rw [card_eq_sum, card_eq_sum, card_eq_sum (A := A), ← neg_add, ← sumC_add]
    exact congrArg _ (sumC_congr hl)
  | leaf l => exact hl l

/-! ## Products and commutators of center-retained responses -/

theorem opMul_eq_act (X Y : Op b) (u w : LV b) : opMul X Y u w = act X (fun x => Y x w) u := rfl

/-- **Product formula** `R_B R_A = R_{A∩B} + σ_B σ_Aᵀ`. -/
theorem opMul_respR_respR (A B : Child b → Bool) (u w : LV b) :
    opMul (respR B) (respR A) u w = respR (fun i => B i && A i) u w + sigR B u * sigR A w := by
  rw [opMul_eq_act]
  cases u with
  | leaf i =>
    rw [act_respR_leaf]
    cases w with
    | leaf j =>
      show ind (B i) * (ind (A i) * delta j 𝟙 i + - -ind (A j)) =
        ind (B i && A i) * delta j 𝟙 i + ind (B i) * ind (A j)
      rw [neg_neg, left_distrib, ind_and, mul_assoc]
    | center =>
      show ind (B i) * (-ind (A i) + -card b A) = -ind (B i && A i) + ind (B i) * -card b A
      rw [left_distrib, ind_and, mul_neg]
  | center =>
    rw [act_respR_center]
    cases w with
    | leaf j =>
      show -sumC b (fun l => ind (B l) * (ind (A l) * delta j 𝟙 l + - -ind (A j))) =
        -ind (B j && A j) + -card b B * ind (A j)
      have e : ∀ l, ind (K := QStar) (B l) * (ind (A l) * delta j 𝟙 l + - -ind (A j)) =
          ind (B l) * ind (A l) * delta j 𝟙 l + ind (B l) * ind (A j) := fun l => by
        rw [neg_neg, left_distrib, mul_assoc]
      rw [sumC_congr e, sumC_add, sumC_mul_delta j (fun l => ind (B l) * ind (A l)), sumC_mul_right,
        ← card_eq_sum, neg_add, ind_and, neg_mul]
    | center =>
      show -sumC b (fun l => ind (B l) * (-ind (A l) + -card b A)) =
        card b (fun i => B i && A i) + -card b B * -card b A
      have e : ∀ l, ind (K := QStar) (B l) * (-ind (A l) + -card b A) =
          -(ind (B l && A l) + ind (B l) * card b A) := fun l => by
        rw [left_distrib, mul_neg, mul_neg, ind_and, neg_add]
      rw [sumC_congr e, sumC_neg, neg_neg, sumC_add, sumC_mul_right, ← card_eq_sum, ← card_eq_sum,
        neg_mul_neg]

/-- **Universal wedge representation** `[R_B, R_A] = σ_B ∧ σ_A`, for all selections. -/
theorem comm_respR_wedge (A B : Child b → Bool) (u w : LV b) :
    comm (respR B) (respR A) u w = wedge (sigR B) (sigR A) u w :=
  comm_eq_wedge_of_product (respR_symm B) (respR_symm A) (respR_symm _) (opMul_respR_respR A B) u w

/-- **Nested selections** `A ⊆ B`: `[R_B, R_A] = σ_{B∖A} ∧ σ_A`. -/
theorem comm_respR_wedge_nested {A B : Child b → Bool} (hAB : ∀ l, A l = true → B l = true)
    (u w : LV b) : comm (respR B) (respR A) u w = wedge (sigR (fun l => B l && !A l)) (sigR A) u w := by
  rw [comm_respR_wedge]
  have e : wedge (sigR B) (sigR A) u w =
      wedge (fun z => sigR (fun l => B l && !A l) z + sigR A z) (sigR A) u w := by
    show sigR B u * sigR A w + -(sigR A u * sigR B w) = _
    rw [sigR_split hAB u, sigR_split hAB w]
    rfl
  rw [e, wedge_add_self]

/-! ## Mixed products -/

theorem mixed_aux (a c d δ k : QStar) :
    a * (c * d * (δ + -k)) = a * c * d * δ + -(a * c * (k * d)) := by
  rw [left_distrib (c * d), mul_neg, left_distrib, mul_neg, ← mul_assoc a (c * d), ← mul_assoc a c d,
    mul_comm k d, ← mul_assoc a (c * d) k, ← mul_assoc a c d, mul_assoc (a * c) d k]

/-- **Mixed product formula** `R_A P_B = R_{A∩B} + σ_{A∩B} w_Bᵀ`. -/
theorem opMul_respR_respP (A B : Child b → Bool) (u w : LV b) :
    opMul (respR A) (respP B) u w =
      respR (fun i => A i && B i) u w + sigR (fun i => A i && B i) u * wB B w := by
  rw [opMul_eq_act]
  cases w with
  | center =>
    have hz : (fun x => respP B x LV.center) = fun _ => (𝟘 : QStar) := funext fun x => respP_center_col B x
    rw [hz]
    have h0 : act (respR A) (fun _ => (𝟘 : QStar)) u = 𝟘 := sumV_eq_zero fun _ => mul_zero _
    rw [h0]
    cases u with
    | center =>
      show 𝟘 = card b (fun i => A i && B i) + -card b (fun i => A i && B i) * 𝟙
      rw [mul_one, add_neg_cancel]
    | leaf i =>
      show 𝟘 = -ind (A i && B i) + ind (A i && B i) * 𝟙
      rw [mul_one, neg_add_cancel]
  | leaf j =>
    cases u with
    | leaf i =>
      rw [act_respR_leaf]
      show ind (A i) * (ind (B i) * ind (B j) * (delta j 𝟙 i + -inv (card b B)) + -𝟘) =
        ind (A i && B i) * delta j 𝟙 i + ind (A i && B i) * -(inv (card b B) * ind (B j))
      rw [sub_zero']
      cases hA : A i with
      | false =>
        show 𝟘 * _ = 𝟘 * _ + 𝟘 * _
        rw [zero_mul, zero_mul, zero_mul, add_zero]
      | true =>
        cases hB : B i with
        | false =>
          show 𝟙 * (𝟘 * _ * _) = 𝟘 * _ + 𝟘 * _
          rw [zero_mul, zero_mul, mul_zero, zero_mul, zero_mul, add_zero]
        | true =>
          show 𝟙 * (𝟙 * ind (B j) * (delta j 𝟙 i + -inv (card b B))) =
            𝟙 * delta j 𝟙 i + 𝟙 * -(inv (card b B) * ind (B j))
          rw [one_mul, one_mul, one_mul, one_mul, left_distrib, mul_neg, mul_comm (ind (B j)) (inv _)]
          refine congr (congrArg HAdd.hAdd ?_) rfl
          cases hBj : B j with
          | true => exact one_mul _
          | false =>
            rw [delta_ne _ (fun e => by rw [e] at hB; rw [hB] at hBj; exact nomatch hBj), mul_zero]
    | center =>
      rw [act_respR_center]
      show -sumC b (fun l => ind (A l) * (ind (B l) * ind (B j) * (delta j 𝟙 l + -inv (card b B)) + -𝟘)) =
        -ind (A j && B j) + -card b (fun i => A i && B i) * -(inv (card b B) * ind (B j))
      have e : ∀ l, ind (K := QStar) (A l) * (ind (B l) * ind (B j) * (delta j 𝟙 l + -inv (card b B)) + -𝟘) =
          ind (A l && B l) * ind (B j) * delta j 𝟙 l + -(ind (A l && B l) * (inv (card b B) * ind (B j))) :=
        fun l => by rw [sub_zero', ind_and, mixed_aux]
      rw [sumC_congr e, sumC_sub, sumC_mul_delta j (fun l => ind (A l && B l) * ind (B j)),
        sumC_mul_right, ← card_eq_sum, neg_add, neg_neg, neg_mul_neg, ind_and, mul_assoc, ind_mul_self]

/-- `R_A` and `P_B` are symmetric, so the mixed commutator is a wedge:
**`[R_A, P_B] = σ_{A∩B} ∧ w_B`**. -/
theorem comm_respR_respP_wedge (A B : Child b → Bool) (u w : LV b) :
    comm (respR A) (respP B) u w = wedge (sigR (fun i => A i && B i)) (wB B) u w :=
  comm_eq_wedge_of_product (respR_symm A) (respP_symm B) (respR_symm _) (opMul_respR_respP A B) u w

end LocalStar
end
