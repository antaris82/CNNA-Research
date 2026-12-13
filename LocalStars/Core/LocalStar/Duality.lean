module

public import LocalStar.DtN
public import LocalStar.Transitions

@[expose] public section

/-!
# Algebraic duality of the local response (Task 10, Part VI)

All statements are on the labelled star carrier `V = LV b → QStar` with its finite pairing `pair`.

* **Algebraic dual.**  `IsLin φ` (additive and homogeneous functionals `V → QStar`).  Every linear
  functional is the pairing with its coefficient vector `coef φ x = φ (e_x)` (`lin_repr`), and the
  coefficient vector is unique (`coef_unique`): `V* ≅ V` through `pair`.
* **Response duality map** `respDual X u = ⟨·, X u⟩` (`λ_X : V → V*`): linear (`respDual_isLin`),
  symmetric for symmetric `X` (`respDual_symm`), equal to the DtN matrix on unit potentials
  (`respDual_matrix`).  For `X = R_A`: kernel = potentials constant on the retained boundary
  `{r} ∪ A` (`respDualR_kernel`), image = functionals vanishing on absent leaves and on constants
  (`respDualR_image`), invariance under the constant gauge (`respDualR_gauge`).  For `X = P_A`
  analogously (`respDualP_kernel`, `respDualP_image`).  Hence on the retained carrier modulo
  constants the induced map is injective with image exactly the functionals of that quotient; no
  isomorphism `V ≅ V*` via `λ` is claimed before removing the kernel.
* **Finite transverse duality** for nonempty `A`: on `T_A = {x : x_r = 0, x = 0 off A,
  Σ_A x = 0}` the pairing `B_A(x, y) = Σ_{i∈A} x_i y_i` equals `⟨y, P_A x⟩`
  (`transverse_pairing_eq`); it is nondegenerate (`transverse_nondegenerate`), and every functional
  linear on `T_A` is represented by the unique element `Σ_{i∈A} φ(p_i) p_i`, with the projected
  frame `p_i = e_i − |A|⁻¹ 1_A` (`transverse_duality`, `transverse_duality_unique`).
* **Duality under Schur reduction** (center elimination, `A ≠ ∅`): with the harmonic extension
  `H f` (center value = retained mean) one has `R_A (H f) = P_A f` (`respR_harm_eq_respP`), hence
  `λ_R ∘ H = λ_P` as functionals on `V` (`dual_schur_compat`), `λ_R(Hf)(Hg) = λ_P(f)(g)`
  (`dual_schur_pullback`), and `λ_R(Hf)` depends only on the leaf values of its argument
  (`dual_schur_restriction`): restriction of potentials and pullback of functionals act in
  opposite directions.
* **Skew forms** `ω_C(u, v) = ⟨u, C v⟩`: alternating for skew `C` (`skewForm_alt`); well defined on
  `V / ⟨1⟩` when `C` has zero row sums (`skewForm_gauge_left`, `skewForm_gauge_right`);
  `ω_{u∧v}(x, y) = ⟨x,u⟩⟨v,y⟩ − ⟨x,v⟩⟨u,y⟩` (`skewForm_wedge`), so
  `ω_{[R_B,R_A]} = φ_B ∧ φ_A` with the current functionals `φ_X = ⟨σ_X, ·⟩` (`skewForm_RR`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Linear functionals and their representation -/

/-- Linear functionals on the star carrier. -/
structure IsLin (φ : (LV b → QStar) → QStar) : Prop where
  add : ∀ f g, φ (fun x => f x + g x) = φ f + φ g
  smul : ∀ (a : QStar) f, φ (fun x => a * f x) = a * φ f

theorem IsLin.zero {φ : (LV b → QStar) → QStar} (h : IsLin φ) : φ (fun _ => 𝟘) = 𝟘 := by
  have e := h.smul 𝟘 (fun _ => 𝟘)
  rw [zero_mul] at e
  rw [e, zero_mul]

theorem IsLin.sumC {φ : (LV b → QStar) → QStar} (h : IsLin φ) :
    (n : TreeN) → (g : Child n → LV b → QStar) →
      φ (fun y => FinSum.sumC n (fun i => g i y)) = FinSum.sumC n (fun i => φ (g i))
  | [], _ => h.zero
  | c :: n, g => by
    rw [sumC_cons]
    have e : (fun y => FinSum.sumC (c :: n) (fun i => g i y)) =
        fun y => FinSum.sumC n (fun i => g (Child.incl c i) y) + g (Child.last c n) y :=
      funext fun y => sumC_cons c n (fun i => g i y)
    rw [e, h.add, IsLin.sumC h n (fun i => g (Child.incl c i))]

/-- The coefficient vector of a functional. -/
def coef (φ : (LV b → QStar) → QStar) : LV b → QStar := fun x => φ (dV x)

theorem expand (f : LV b → QStar) :
    f = fun y => f LV.center * dV LV.center y + FinSum.sumC b (fun i => f (LV.leaf i) * dV (LV.leaf i) y) := by
  funext y
  conv => lhs; rw [← sumV_dV y f]
  show dV y LV.center * f LV.center + FinSum.sumC b (fun i => dV y (LV.leaf i) * f (LV.leaf i)) = _
  rw [dV_symm y LV.center, mul_comm (dV LV.center y)]
  refine congrArg (HAdd.hAdd _) ?_
  exact sumC_congr fun i => by rw [dV_symm y (LV.leaf i), mul_comm]

/-- **Representation of the algebraic dual**: `φ f = ⟨coef φ, f⟩`. -/
theorem lin_repr {φ : (LV b → QStar) → QStar} (h : IsLin φ) (f : LV b → QStar) :
    φ f = pair (coef φ) f := by
  conv => lhs; rw [expand f]
  rw [h.add, h.smul, IsLin.sumC h b (fun i y => f (LV.leaf i) * dV (LV.leaf i) y)]
  show _ = coef φ LV.center * f LV.center + FinSum.sumC b (fun i => coef φ (LV.leaf i) * f (LV.leaf i))
  rw [mul_comm]
  refine congr (congrArg HAdd.hAdd rfl) ?_
  exact sumC_congr fun i => by rw [h.smul, mul_comm]; rfl

theorem pair_isLin (g : LV b → QStar) : IsLin (fun f => pair g f) :=
  ⟨fun f h => by
    show sumV b (fun x => g x * (f x + h x)) = sumV b (fun x => g x * f x) + sumV b (fun x => g x * h x)
    rw [← sumV_add]
    exact sumV_congr fun x => left_distrib _ _ _,
   fun a f => pair_smul g f a⟩

theorem pair_dV (x : LV b) (g : LV b → QStar) : pair (dV x) g = g x := sumV_dV x g

/-- Uniqueness of the representing vector. -/
theorem coef_unique {g g' : LV b → QStar} (h : ∀ f, pair g f = pair g' f) (x : LV b) : g x = g' x := by
  have e := h (dV x)
  rw [pair_comm g, pair_comm g', pair_dV, pair_dV] at e
  exact e

/-! ## The response duality map -/

/-- `λ_X(u) = ⟨·, X u⟩`. -/
def respDual (X : Op b) (u : LV b → QStar) : (LV b → QStar) → QStar := fun v => pair v (act X u)

theorem respDual_isLin (X : Op b) (u : LV b → QStar) : IsLin (respDual X u) :=
  pair_isLin_left (act X u)
where
  pair_isLin_left (g : LV b → QStar) : IsLin (fun v => pair v g) :=
    ⟨fun f h => by
      show sumV b (fun x => (f x + h x) * g x) = sumV b (fun x => f x * g x) + sumV b (fun x => h x * g x)
      rw [← sumV_add]
      exact sumV_congr fun x => right_distrib _ _ _,
     fun a f => by
      show sumV b (fun x => a * f x * g x) = a * sumV b (fun x => f x * g x)
      rw [← sumV_mul_left]
      exact sumV_congr fun x => mul_assoc _ _ _⟩

theorem act_lin (X : Op b) (u u' : LV b → QStar) (a c : QStar) (x : LV b) :
    act X (fun y => a * u y + c * u' y) x = a * act X u x + c * act X u' x := by
  show sumV b (fun y => X x y * (a * u y + c * u' y)) =
    a * sumV b (fun y => X x y * u y) + c * sumV b (fun y => X x y * u' y)
  rw [← sumV_mul_left, ← sumV_mul_left, ← sumV_add]
  exact sumV_congr fun y => by rw [left_distrib, mul_left_comm, mul_left_comm (X x y) c]

/-- Linearity of `λ_X` in its argument. -/
theorem respDual_lin (X : Op b) (u u' v : LV b → QStar) (a c : QStar) :
    respDual X (fun y => a * u y + c * u' y) v = a * respDual X u v + c * respDual X u' v := by
  show pair v (act X _) = a * pair v (act X u) + c * pair v (act X u')
  rw [show act X (fun y => a * u y + c * u' y) = fun x => a * act X u x + c * act X u' x from
    funext (act_lin X u u' a c), pair_lin]

theorem pair_act_symm {X : Op b} (hX : IsSymm X) (u v : LV b → QStar) :
    pair v (act X u) = pair u (act X v) := by
  show sumV b (fun x => v x * sumV b (fun y => X x y * u y)) =
    sumV b (fun y => u y * sumV b (fun x => X y x * v x))
  have e1 : ∀ x, v x * sumV b (fun y => X x y * u y) = sumV b (fun y => v x * (X x y * u y)) :=
    fun x => (sumV_mul_left _ _).symm
  have e2 : ∀ y, u y * sumV b (fun x => X y x * v x) = sumV b (fun x => u y * (X y x * v x)) :=
    fun y => (sumV_mul_left _ _).symm
  rw [sumV_congr e1, sumV_congr e2, sumV_swap]
  refine sumV_congr fun y => sumV_congr fun x => ?_
  rw [hX y x, mul_left_comm (v x), mul_left_comm (u y), mul_comm (v x) (u y)]

/-- Symmetry of the response pairing. -/
theorem respDual_symm {X : Op b} (hX : IsSymm X) (u v : LV b → QStar) :
    respDual X u v = respDual X v u := pair_act_symm hX u v

/-- Agreement with the DtN matrix. -/
theorem respDual_matrix (X : Op b) (u w : LV b) : respDual X (dV w) (dV u) = X u w := by
  show pair (dV u) (act X (dV w)) = X u w
  rw [pair_dV, act_dV]

/-- The response functional vanishes iff the response current vanishes. -/
theorem respDual_zero_iff (X : Op b) (u : LV b → QStar) :
    (∀ v, respDual X u v = 𝟘) ↔ ∀ x, act X u x = 𝟘 := by
  constructor
  · intro h x
    have e := h (dV x)
    show act X u x = 𝟘
    rw [← e]
    show act X u x = pair (dV x) (act X u)
    rw [pair_dV]
  · intro h v
    show sumV b (fun x => v x * act X u x) = 𝟘
    exact sumV_eq_zero fun x => by rw [h x, mul_zero]

/-- **Kernel of `λ_{R_A}`**: the potentials constant on the retained boundary `{r} ∪ A`. -/
theorem respDualR_kernel (A : Child b → Bool) (u : LV b → QStar) :
    (∀ v, respDual (respR A) u v = 𝟘) ↔ ∀ i, A i = true → u (LV.leaf i) = u LV.center := by
  rw [respDual_zero_iff]
  exact respR_kernel A u

/-- **Image of `λ_{R_A}`**: exactly the linear functionals vanishing on the absent leaves and on
the constant potential. -/
theorem respDualR_image (A : Child b → Bool) {φ : (LV b → QStar) → QStar} (hφ : IsLin φ) :
    (∃ u, ∀ v, φ v = respDual (respR A) u v) ↔
      (∀ i, A i = false → φ (dV (LV.leaf i)) = 𝟘) ∧ φ (fun _ => 𝟙) = 𝟘 := by
  have hsum : φ (fun _ => 𝟙) = sumV b (coef φ) := by
    rw [lin_repr hφ]
    exact sumV_congr fun x => mul_one _
  constructor
  · intro ⟨u, hu⟩
    have hc : ∀ x, coef φ x = act (respR A) u x := fun x => by
      show φ (dV x) = _
      rw [hu]
      show pair (dV x) (act (respR A) u) = _
      rw [pair_dV]
    obtain ⟨h1, h2⟩ := (respR_range A (coef φ)).mp ⟨u, fun x => (hc x).symm⟩
    exact ⟨h1, by rw [hsum]; exact h2⟩
  · intro ⟨h1, h2⟩
    rw [hsum] at h2
    obtain ⟨u, hu⟩ := (respR_range A (coef φ)).mpr ⟨h1, h2⟩
    refine ⟨u, fun v => ?_⟩
    rw [lin_repr hφ, pair_comm]
    show pair v (coef φ) = pair v (act _ u)
    exact sumV_congr fun x => by rw [hu x]

/-- **Constant gauge**: `λ_{R_A}` is invariant under adding a constant potential. -/
theorem respDualR_gauge (A : Child b → Bool) (u v : LV b → QStar) (c : QStar) :
    respDual (respR A) (fun y => u y + c) v = respDual (respR A) u v := by
  have e : act (respR A) (fun y => u y + c) = act (respR A) u := funext fun x => by
    have h := act_lin (respR A) u (fun _ => 𝟙) 𝟙 c x
    have hz : act (respR A) (fun _ => (𝟙 : QStar)) x = 𝟘 := by
      show sumV b (fun w => respR A x w * 𝟙) = 𝟘
      rw [sumV_congr (fun w => mul_one _)]
      exact respR_row_sum A x
    rw [hz, mul_zero, add_zero, one_mul] at h
    rw [← h]
    exact sumV_congr fun y => by
      show _ * (_ + c) = _ * (𝟙 * _ + c * 𝟙)
      rw [one_mul, mul_one]
  show pair v (act (respR A) (fun y => u y + c)) = pair v (act (respR A) u)
  rw [e]

/-- **Kernel of `λ_{P_A}`**: the potentials constant on the retained children. -/
theorem respDualP_kernel (A : Child b → Bool) (u : LV b → QStar) :
    (∀ v, respDual (respP A) u v = 𝟘) ↔
      ∀ i j, A i = true → A j = true → u (LV.leaf i) = u (LV.leaf j) := by
  rw [respDual_zero_iff]
  exact respP_kernel A u

/-- **Image of `λ_{P_A}`**: exactly the linear functionals vanishing at the center, on the absent
leaves and on constants. -/
theorem respDualP_image (A : Child b → Bool) {φ : (LV b → QStar) → QStar} (hφ : IsLin φ) :
    (∃ u, ∀ v, φ v = respDual (respP A) u v) ↔
      φ (dV LV.center) = 𝟘 ∧ (∀ i, A i = false → φ (dV (LV.leaf i)) = 𝟘) ∧ φ (fun _ => 𝟙) = 𝟘 := by
  have hsum : φ (fun _ => 𝟙) = sumV b (coef φ) := by
    rw [lin_repr hφ]
    exact sumV_congr fun x => mul_one _
  constructor
  · intro ⟨u, hu⟩
    have hc : ∀ x, coef φ x = act (respP A) u x := fun x => by
      show φ (dV x) = _
      rw [hu]
      show pair (dV x) (act (respP A) u) = _
      rw [pair_dV]
    obtain ⟨h0, h1, h2⟩ := (respP_range A (coef φ)).mp ⟨u, fun x => (hc x).symm⟩
    exact ⟨h0, h1, by rw [hsum]; exact h2⟩
  · intro ⟨h0, h1, h2⟩
    rw [hsum] at h2
    obtain ⟨u, hu⟩ := (respP_range A (coef φ)).mpr ⟨h0, h1, h2⟩
    refine ⟨u, fun v => ?_⟩
    rw [lin_repr hφ, pair_comm]
    show pair v (coef φ) = pair v (act _ u)
    exact sumV_congr fun x => by rw [hu x]

/-! ## Finite transverse duality for `P_A` -/

/-- The transverse carrier `T_A`. -/
structure InT (A : Child b → Bool) (x : LV b → QStar) : Prop where
  center : x LV.center = 𝟘
  absent : ∀ i, A i = false → x (LV.leaf i) = 𝟘
  total : sumC b (fun i => x (LV.leaf i)) = 𝟘

theorem inT_leaf_eq (A : Child b → Bool) {x : LV b → QStar} (hx : InT A x) (i : Child b) :
    x (LV.leaf i) = ind (A i) * x (LV.leaf i) := by
  cases hA : A i with
  | true => exact (one_mul _).symm
  | false => rw [hx.absent i hA]; exact (zero_mul _).symm

theorem meanA_inT (A : Child b → Bool) {x : LV b → QStar} (hx : InT A x) : meanA A x = 𝟘 := by
  unfold meanA
  rw [← sumC_congr (inT_leaf_eq A hx), hx.total, mul_zero]

/-- `P_A` is the identity on `T_A`. -/
theorem act_respP_inT (A : Child b → Bool) {x : LV b → QStar} (hx : InT A x) (u : LV b) :
    act (respP A) x u = x u := by
  cases u with
  | center => rw [act_respP_center, hx.center]
  | leaf i => rw [act_respP_leaf, meanA_inT A hx, sub_zero', ← inT_leaf_eq A hx]

/-- The pairing `B_A(x, y) = Σ_{i∈A} x_i y_i`. -/
def pairA (A : Child b → Bool) (x y : LV b → QStar) : QStar :=
  sumC b (fun i => ind (A i) * (x (LV.leaf i) * y (LV.leaf i)))

theorem pairA_eq_pair (A : Child b → Bool) {x : LV b → QStar} (hx : InT A x) (y : LV b → QStar) :
    pairA A x y = pair x y := by
  show _ = x LV.center * y LV.center + sumC b (fun i => x (LV.leaf i) * y (LV.leaf i))
  rw [hx.center, zero_mul, zero_add]
  exact sumC_congr fun i => by rw [← mul_assoc, ← inT_leaf_eq A hx]

/-- **`B_A(x, y) = ⟨y, P_A x⟩` on `T_A`.** -/
theorem transverse_pairing_eq (A : Child b → Bool) {x y : LV b → QStar} (hx : InT A x) :
    pairA A x y = pair y (act (respP A) x) := by
  rw [pairA_eq_pair A hx, pair_comm]
  exact sumV_congr fun u => by rw [act_respP_inT A hx]

/-- **Nondegeneracy** of `B_A` on `T_A`. -/
theorem transverse_nondegenerate (A : Child b → Bool) {x : LV b → QStar} (hx : InT A x)
    (h : ∀ y, InT A y → pairA A x y = 𝟘) (u : LV b) : x u = 𝟘 := by
  have e := h x hx
  rw [pairA_eq_pair A hx] at e
  have e2 := sumC_eq_zero_nonneg b (fun i => x (LV.leaf i) * x (LV.leaf i)) (fun i => mul_self_nonneg _)
    (by show sumC b (fun i => x (LV.leaf i) * x (LV.leaf i)) = 𝟘
        have e3 : pair x x = x LV.center * x LV.center + sumC b (fun i => x (LV.leaf i) * x (LV.leaf i)) := rfl
        rw [e3, hx.center, zero_mul, zero_add] at e
        exact e)
  cases u with
  | center => exact hx.center
  | leaf i => exact eq_zero_of_mul_self_eq_zero (e2 i)

/-- The projected frame vector `p_i = e_i − |A|⁻¹ 1_A` (zero at the center). -/
def pframe (A : Child b → Bool) (i : Child b) : LV b → QStar
  | LV.center => 𝟘
  | LV.leaf l => delta i 𝟙 l + -(inv (card b A) * ind (A l))

theorem pframe_inT {A : Child b → Bool} {i : Child b} (hi : A i = true) : InT A (pframe A i) := by
  have hk := card_ne_zero (K := QStar) hi
  refine ⟨rfl, fun l hl => ?_, ?_⟩
  · show delta i 𝟙 l + -(inv (card b A) * ind (A l)) = 𝟘
    have hne : l ≠ i := fun e => by rw [e, hi] at hl; exact nomatch hl
    rw [delta_ne _ hne, hl, ind_false, mul_zero, zero_add, neg_zero]
  · show sumC b (fun l => delta i 𝟙 l + -(inv (card b A) * ind (A l))) = 𝟘
    rw [sumC_sub, sumC_delta, sumC_mul_left, ← card_eq_sum, inv_mul_self hk, add_neg_cancel]

/-- `B_A(p_i, y) = y_i` for `y ∈ T_A`. -/
theorem pairA_pframe (A : Child b → Bool) {i : Child b} (hi : A i = true) {y : LV b → QStar}
    (hy : InT A y) : pairA A (pframe A i) y = y (LV.leaf i) := by
  rw [pairA_eq_pair A (pframe_inT hi)]
  show 𝟘 * y LV.center + sumC b (fun l => (delta i 𝟙 l + -(inv (card b A) * ind (A l))) * y (LV.leaf l)) = _
  rw [zero_mul, zero_add, sumC_congr (fun l => by rw [right_distrib, neg_mul, mul_assoc]), sumC_sub,
    sumC_delta_mul, sumC_mul_left, ← sumC_congr (inT_leaf_eq A hy), hy.total, mul_zero, sub_zero']

/-- Every `y ∈ T_A` is the frame expansion `y = Σ_i [i∈A] y_i p_i`. -/
theorem frame_expand (A : Child b → Bool) {y : LV b → QStar} (hy : InT A y) (u : LV b) :
    y u = sumC b (fun i => ind (A i) * y (LV.leaf i) * pframe A i u) := by
  cases u with
  | center =>
    rw [hy.center]
    exact (sumC_eq_zero fun i => mul_zero _).symm
  | leaf l =>
    show _ = sumC b (fun i => ind (A i) * y (LV.leaf i) * (delta i 𝟙 l + -(inv (card b A) * ind (A l))))
    rw [sumC_congr (fun i => by rw [left_distrib, mul_neg]), sumC_sub,
      sumC_congr (g := fun i => ind (A i) * y (LV.leaf i) * delta l 𝟙 i) (fun i => by rw [delta_comm]),
      sumC_mul_delta l (fun i => ind (A i) * y (LV.leaf i)), sumC_mul_right,
      ← sumC_congr (inT_leaf_eq A hy), hy.total, zero_mul, sub_zero', ← inT_leaf_eq A hy]

/-- Functionals linear on `T_A`. -/
structure IsLinT (A : Child b → Bool) (φ : (LV b → QStar) → QStar) : Prop where
  add : ∀ f g, InT A f → InT A g → φ (fun x => f x + g x) = φ f + φ g
  smul : ∀ (a : QStar) f, InT A f → φ (fun x => a * f x) = a * φ f

theorem inT_add {A : Child b → Bool} {f g : LV b → QStar} (hf : InT A f) (hg : InT A g) :
    InT A (fun x => f x + g x) :=
  ⟨by show f _ + g _ = 𝟘; rw [hf.center, hg.center, add_zero],
   fun i hi => by show f _ + g _ = 𝟘; rw [hf.absent i hi, hg.absent i hi, add_zero],
   by show sumC b (fun i => f (LV.leaf i) + g (LV.leaf i)) = 𝟘; rw [sumC_add, hf.total, hg.total, add_zero]⟩

theorem inT_smul {A : Child b → Bool} (a : QStar) {f : LV b → QStar} (hf : InT A f) :
    InT A (fun x => a * f x) :=
  ⟨by show a * f _ = 𝟘; rw [hf.center, mul_zero],
   fun i hi => by show a * f _ = 𝟘; rw [hf.absent i hi, mul_zero],
   by show sumC b (fun i => a * f (LV.leaf i)) = 𝟘; rw [sumC_mul_left, hf.total, mul_zero]⟩

theorem inT_zero (A : Child b → Bool) : InT A (fun _ => 𝟘) :=
  ⟨rfl, fun _ _ => rfl, sumC_zero b⟩

theorem inT_sumC (A : Child b → Bool) : (n : TreeN) → (g : Child n → LV b → QStar) →
    (∀ i, InT A (g i)) → InT A (fun y => FinSum.sumC n (fun i => g i y))
  | [], _, _ => inT_zero A
  | c :: n, g, h => by
    have e : (fun y => FinSum.sumC (c :: n) (fun i => g i y)) =
        fun y => FinSum.sumC n (fun i => g (Child.incl c i) y) + g (Child.last c n) y :=
      funext fun y => sumC_cons c n (fun i => g i y)
    rw [e]
    exact inT_add (inT_sumC A n (fun i => g (Child.incl c i)) (fun i => h _)) (h _)

theorem IsLinT.zero {A : Child b → Bool} {φ : (LV b → QStar) → QStar} (h : IsLinT A φ) :
    φ (fun _ => 𝟘) = 𝟘 := by
  calc
    φ (fun _ => 𝟘) = φ (fun _ => 𝟘 * (𝟘 : QStar)) :=
      congrArg φ (funext fun _ => (zero_mul (𝟘 : QStar)).symm)
    _ = 𝟘 * φ (fun _ => 𝟘) := h.smul 𝟘 (fun _ => 𝟘) (inT_zero A)
    _ = 𝟘 := zero_mul _

theorem IsLinT.sumC {A : Child b → Bool} {φ : (LV b → QStar) → QStar} (h : IsLinT A φ) :
    (n : TreeN) → (g : Child n → LV b → QStar) → (∀ i, InT A (g i)) →
      φ (fun y => FinSum.sumC n (fun i => g i y)) = FinSum.sumC n (fun i => φ (g i))
  | [], _, _ => h.zero
  | c :: n, g, hg => by
    rw [sumC_cons]
    have e : (fun y => FinSum.sumC (c :: n) (fun i => g i y)) =
        fun y => FinSum.sumC n (fun i => g (Child.incl c i) y) + g (Child.last c n) y :=
      funext fun y => sumC_cons c n (fun i => g i y)
    rw [e, h.add _ _ (inT_sumC A n _ (fun i => hg _)) (hg _),
      IsLinT.sumC h n (fun i => g (Child.incl c i)) (fun i => hg _)]

/-- The selected frame vector `[i∈A] p_i` (zero for absent `i`). -/
def pframeSel (A : Child b → Bool) (i : Child b) : LV b → QStar := fun u => ind (A i) * pframe A i u

theorem pframeSel_inT (A : Child b → Bool) (i : Child b) : InT A (pframeSel A i) := by
  cases hi : A i with
  | true =>
    have e : pframeSel A i = fun u => 𝟙 * pframe A i u := by unfold pframeSel; rw [hi]; rfl
    rw [e]
    exact inT_smul 𝟙 (pframe_inT hi)
  | false =>
    have e : pframeSel A i = fun _ => 𝟘 := funext fun u => by unfold pframeSel; rw [hi]; exact zero_mul _
    rw [e]
    exact inT_zero A

/-- The explicit inverse of the transverse duality map: `x_φ = Σ_{i∈A} φ(p_i) p_i`. -/
def dualInv (A : Child b → Bool) (φ : (LV b → QStar) → QStar) : LV b → QStar :=
  fun u => sumC b (fun i => φ (pframeSel A i) * pframeSel A i u)

theorem dualInv_inT (A : Child b → Bool) (φ : (LV b → QStar) → QStar) : InT A (dualInv A φ) :=
  inT_sumC A b (fun i u => φ (pframeSel A i) * pframeSel A i u)
    (fun i => inT_smul _ (pframeSel_inT A i))

theorem pairA_lin_left (A : Child b → Bool) (y : LV b → QStar) :
    (n : TreeN) → (c : Child n → QStar) → (g : Child n → LV b → QStar) →
      pairA A (fun u => FinSum.sumC n (fun i => c i * g i u)) y = FinSum.sumC n (fun i => c i * pairA A (g i) y)
  | [], _, _ => sumC_eq_zero fun l => by show ind (A l) * (𝟘 * y (LV.leaf l)) = 𝟘; rw [zero_mul, mul_zero]
  | c0 :: n, c, g => by
    have ih := pairA_lin_left A y n (fun i => c (Child.incl c0 i)) (fun i => g (Child.incl c0 i))
    rw [sumC_cons, ← ih]
    unfold pairA
    rw [← sumC_mul_left, ← sumC_add]
    refine sumC_congr fun l => ?_
    show ind (A l) * (FinSum.sumC (c0 :: n) (fun i => c i * g i (LV.leaf l)) * y (LV.leaf l)) =
      ind (A l) * (FinSum.sumC n (fun i => c (Child.incl c0 i) * g (Child.incl c0 i) (LV.leaf l)) * y (LV.leaf l)) +
        c (Child.last c0 n) * (ind (A l) * (g (Child.last c0 n) (LV.leaf l) * y (LV.leaf l)))
    rw [sumC_cons, right_distrib, left_distrib, mul_assoc (c _), mul_left_comm (ind (A l)) (c _)]

/-- **Transverse duality (surjectivity, explicit inverse)**: every functional linear on `T_A` is
`B_A(x_φ, ·)` on `T_A`, with `x_φ = Σ_{i∈A} φ(p_i) p_i ∈ T_A`. -/
theorem transverse_duality (A : Child b → Bool) {φ : (LV b → QStar) → QStar} (hφ : IsLinT A φ)
    {y : LV b → QStar} (hy : InT A y) : pairA A (dualInv A φ) y = φ y := by
  unfold dualInv
  rw [pairA_lin_left A y b (fun i => φ (pframeSel A i)) (pframeSel A)]
  have hy' : y = fun u => FinSum.sumC b (fun i => y (LV.leaf i) * pframeSel A i u) :=
    funext fun u => by
      rw [frame_expand A hy u]
      exact sumC_congr fun i => by unfold pframeSel; rw [mul_comm (ind (A i)), mul_assoc]
  conv => rhs; rw [hy']
  rw [IsLinT.sumC hφ b (fun i u => y (LV.leaf i) * pframeSel A i u)
    (fun i => inT_smul _ (pframeSel_inT A i))]
  refine sumC_congr fun i => ?_
  rw [hφ.smul _ _ (pframeSel_inT A i)]
  cases hi : A i with
  | false =>
    have e : pframeSel A i = fun u => 𝟘 * pframe A i u := by unfold pframeSel; rw [hi]; rfl
    have e2 : pairA A (pframeSel A i) y = 𝟘 := by
      rw [e]
      exact sumC_eq_zero fun l => by
        show ind (A l) * (𝟘 * pframe A i (LV.leaf l) * y (LV.leaf l)) = 𝟘
        rw [zero_mul, zero_mul, mul_zero]
    rw [e2, mul_zero, hy.absent i hi, zero_mul]
  | true =>
    have e : pframeSel A i = fun u => 𝟙 * pframe A i u := by unfold pframeSel; rw [hi]; rfl
    have e2 : pairA A (pframeSel A i) y = y (LV.leaf i) := by
      rw [← pairA_pframe A hi hy]
      unfold pairA
      exact sumC_congr fun l => by rw [e]; show _ * (𝟙 * _ * _) = _; rw [one_mul]
    rw [e2, mul_comm]

/-- **Uniqueness** of the representing element. -/
theorem transverse_duality_unique (A : Child b → Bool) {x x' : LV b → QStar} (hx : InT A x)
    (hx' : InT A x') (h : ∀ y, InT A y → pairA A x y = pairA A x' y) (u : LV b) : x u = x' u := by
  have hd : InT A (fun z => x z + -x' z) := inT_add hx (by
    have e := inT_smul (-𝟙) hx'
    exact ⟨by rw [← e.center]; show -x' _ = -𝟙 * x' _; rw [neg_mul, one_mul],
      fun i hi => by rw [← e.absent i hi]; show -x' _ = -𝟙 * x' _; rw [neg_mul, one_mul],
      by rw [← e.total]; exact sumC_congr fun i => by show -x' _ = -𝟙 * x' _; rw [neg_mul, one_mul]⟩)
  have hz := transverse_nondegenerate A hd (fun y hy => by
    show sumC b (fun i => ind (A i) * ((x (LV.leaf i) + -x' (LV.leaf i)) * y (LV.leaf i))) = 𝟘
    have e := h y hy
    unfold pairA at e
    rw [sumC_congr (fun i => by rw [right_distrib, neg_mul, left_distrib, mul_neg]), sumC_sub, e,
      add_neg_cancel]) u
  exact (sub_eq_zero_iff _ _).mp hz

/-! ## Duality under Schur reduction (center elimination) -/

/-- Harmonic extension over the center: the center takes the retained mean. -/
def harmC (A : Child b → Bool) (f : LV b → QStar) : LV b → QStar
  | LV.center => meanA A f
  | LV.leaf i => f (LV.leaf i)

theorem meanA_harmC (A : Child b → Bool) (f : LV b → QStar) : meanA A (harmC A f) = meanA A f := rfl

/-- **`R_A (H f) = P_A f`** for nonempty `A`: the center-retained response of the harmonic
extension is the center-eliminated response (zero current at the eliminated center). -/
theorem respR_harm_eq_respP (A : Child b → Bool) (hA : ∃ i, A i = true) (f : LV b → QStar)
    (u : LV b) : act (respR A) (harmC A f) u = act (respP A) f u := by
  cases u with
  | center =>
    rw [act_respR_center, act_respP_center]
    show -sumC b (fun j => ind (A j) * (f (LV.leaf j) + -meanA A f)) = 𝟘
    rw [sum_dev_zero A hA f, neg_zero]
  | leaf i =>
    rw [act_respR_leaf, act_respP_leaf]
    rfl

/-- **Compatibility of the duality maps**: `λ_{R_A} ∘ H = λ_{P_A}`. -/
theorem dual_schur_compat (A : Child b → Bool) (hA : ∃ i, A i = true) (f v : LV b → QStar) :
    respDual (respR A) (harmC A f) v = respDual (respP A) f v := by
  show pair v (act (respR A) (harmC A f)) = pair v (act (respP A) f)
  exact sumV_congr fun u => by rw [respR_harm_eq_respP A hA f u]

/-- `λ_{R_A}(H f)` depends only on the leaf values of its argument (restriction/pullback). -/
theorem dual_schur_restriction (A : Child b → Bool) (hA : ∃ i, A i = true) (f v v' : LV b → QStar)
    (h : ∀ i, v (LV.leaf i) = v' (LV.leaf i)) :
    respDual (respR A) (harmC A f) v = respDual (respR A) (harmC A f) v' := by
  rw [dual_schur_compat A hA, dual_schur_compat A hA]
  show v LV.center * act (respP A) f LV.center + sumC b (fun i => v (LV.leaf i) * act (respP A) f (LV.leaf i)) =
    v' LV.center * act (respP A) f LV.center + sumC b (fun i => v' (LV.leaf i) * act (respP A) f (LV.leaf i))
  rw [act_respP_center, mul_zero, mul_zero, sumC_congr (fun i => by rw [h i])]

/-- **Pulled-back pairing**: `λ_{R_A}(H f)(H g) = λ_{P_A}(f)(g)`. -/
theorem dual_schur_pullback (A : Child b → Bool) (hA : ∃ i, A i = true) (f g : LV b → QStar) :
    respDual (respR A) (harmC A f) (harmC A g) = respDual (respP A) f g := by
  rw [dual_schur_restriction A hA f (harmC A g) g (fun _ => rfl), dual_schur_compat A hA]

/-! ## Skew bilinear forms of commutators -/

/-- `ω_C(u, v) = ⟨u, C v⟩`. -/
def skewForm (C : Op b) (u v : LV b → QStar) : QStar := pair u (act C v)

theorem pair_act_skew {C : Op b} (hC : IsSkew C) (u v : LV b → QStar) :
    pair v (act C u) = -pair u (act C v) := by
  show sumV b (fun x => v x * sumV b (fun y => C x y * u y)) =
    -sumV b (fun y => u y * sumV b (fun x => C y x * v x))
  have e1 : ∀ x, v x * sumV b (fun y => C x y * u y) = sumV b (fun y => v x * (C x y * u y)) :=
    fun x => (sumV_mul_left _ _).symm
  have e2 : ∀ y, u y * sumV b (fun x => C y x * v x) = sumV b (fun x => u y * (C y x * v x)) :=
    fun y => (sumV_mul_left _ _).symm
  rw [sumV_congr e1, sumV_congr e2, sumV_swap, ← sumV_neg]
  refine sumV_congr fun y => ?_
  rw [← sumV_neg]
  refine sumV_congr fun x => ?_
  rw [hC x y, neg_mul, mul_neg]
  refine congrArg Neg.neg ?_
  rw [mul_left_comm (v x), mul_left_comm (u y), mul_comm (v x) (u y)]

/-- **Alternating**: `ω_C(u, v) = −ω_C(v, u)` and `ω_C(u, u) = 0` for skew `C`. -/
theorem skewForm_alt {C : Op b} (hC : IsSkew C) (u v : LV b → QStar) :
    skewForm C u v = -skewForm C v u ∧ skewForm C u u = 𝟘 :=
  ⟨pair_act_skew hC v u, eq_zero_of_eq_neg' (pair_act_skew hC u u)⟩
where
  eq_zero_of_eq_neg' {x : QStar} (h : x = -x) : x = 𝟘 := by
    have e : (𝟙 + 𝟙) * x = 𝟘 := by
      rw [two_mul']
      conv => lhs; rhs; rw [h]
      exact add_neg_cancel x
    rw [← inv_mul_mul_self (two_ne_zero' (K := QStar)) (x := x), e, mul_zero]

theorem act_const_zero {C : Op b} (hr : ∀ u, sumV b (fun w => C u w) = 𝟘) (c : QStar) (x : LV b) :
    act C (fun _ => c) x = 𝟘 := by
  show sumV b (fun w => C x w * c) = 𝟘
  rw [sumV_mul_right, hr x, zero_mul]

/-- Gauge invariance in the second slot (zero row sums). -/
theorem skewForm_gauge_right {C : Op b} (hr : ∀ u, sumV b (fun w => C u w) = 𝟘) (u v : LV b → QStar)
    (c : QStar) : skewForm C u (fun y => v y + c) = skewForm C u v := by
  have e : act C (fun y => v y + c) = act C v := funext fun x => by
    have h := act_lin C v (fun _ => 𝟙) 𝟙 c x
    rw [show act C (fun _ => (𝟙 : QStar)) x = 𝟘 from act_const_zero hr 𝟙 x, mul_zero, add_zero,
      one_mul] at h
    rw [← h]
    exact sumV_congr fun y => by
      show _ * (_ + c) = _ * (𝟙 * _ + c * 𝟙)
      rw [one_mul, mul_one]
  show pair u (act C _) = pair u (act C v)
  rw [e]

/-- Gauge invariance in the first slot (skew with zero row sums). -/
theorem skewForm_gauge_left {C : Op b} (hC : IsSkew C) (hr : ∀ u, sumV b (fun w => C u w) = 𝟘)
    (u v : LV b → QStar) (c : QStar) : skewForm C (fun y => u y + c) v = skewForm C u v := by
  have h1 := pair_act_skew hC v (fun y => u y + c)
  have h2 := pair_act_skew hC v u
  unfold skewForm
  rw [h1, h2]
  exact congrArg _ (skewForm_gauge_right hr v u c)

/-- `ω_{u∧v}(x, y) = ⟨x,u⟩⟨v,y⟩ − ⟨x,v⟩⟨u,y⟩`. -/
theorem skewForm_wedge (u v x y : LV b → QStar) :
    skewForm (wedge u v) x y = pair x u * pair v y + -(pair x v * pair u y) := by
  unfold skewForm
  rw [show act (wedge u v) y = fun z => pair v y * u z + -pair u y * v z from funext fun z => by
    rw [act_wedge, neg_mul, mul_comm (u z), mul_comm (v z)], pair_lin, neg_mul, mul_comm (pair v y),
    mul_comm (pair u y)]

/-- **`ω_{[R_B,R_A]} = φ_B ∧ φ_A`** with the current functionals `φ_X = ⟨σ_X, ·⟩`. -/
theorem skewForm_RR (A B : Child b → Bool) (x y : LV b → QStar) :
    skewForm (comm (respR B) (respR A)) x y =
      pair (sigR B) x * pair (sigR A) y + -(pair (sigR A) x * pair (sigR B) y) := by
  have e : skewForm (comm (respR B) (respR A)) x y = skewForm (wedge (sigR B) (sigR A)) x y := by
    unfold skewForm
    exact sumV_congr fun z => by rw [act_congr (comm_respR_wedge A B)]
  rw [e, skewForm_wedge, pair_comm x, pair_comm x]

/-- The kernel of `ω_C(u, ·)` is the kernel of `C` (skew `C`). -/
theorem skewForm_kernel {C : Op b} (hC : IsSkew C) (u : LV b → QStar) :
    (∀ v, skewForm C u v = 𝟘) ↔ ∀ x, act C u x = 𝟘 := by
  rw [← respDual_zero_iff]
  have e : ∀ v, respDual C u v = -skewForm C u v := fun v => pair_act_skew hC u v
  constructor
  · intro h v
    rw [e v, h v, neg_zero]
  · intro h v
    have e2 := e v
    rw [h v] at e2
    rw [← neg_neg (skewForm C u v), ← e2, neg_zero]

end LocalStar
end
