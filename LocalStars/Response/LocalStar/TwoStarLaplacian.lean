module

public import LocalStar.Operators
public import LocalStar.TwoStar

@[expose] public section

/-!
# D13. Laplacians on the union carrier: `K₀`, `K₁ = L_left + L_right`

All operators live on **one** explicit finite carrier: the union addresses `UV b` of the two
adjacent stars at `v` and `w = c :: v` (`LocalStar.TwoStar`).

* `inc c e` — the signed incidence vector of the union edge `e` (`+1` at its head, `−1` at its
  tail, `0` elsewhere; `inc_head`, `inc_tail`, `inc_other`);
* `eLap c S` — the Laplacian `Σ_{e ∈ S} conductance · inc_e inc_eᵀ` of a selection `S` of union
  edges (every primitive edge has conductance `1`);
* `K1 c` — the Laplacian of the **entire** two-star network (all union edges);
* `Lleft c`, `Lright c` — the Laplacians of the edges of the first and of the second star;
* `K0` — the outward-star Kirchhoff matrix `lapMat` of the first star, **zero-extended** to the
  union carrier through the address map `pullL`.

Main results: `K1_eq_add` (`K₁ = L_left + L_right`; every edge is counted exactly once since each
union edge belongs to exactly one of the two stars, cf. `uedge_injective`), `K0_eq_Lleft`
(`K₀` is the first-star Laplacian), `Lright_incR`/`Lright_outside` (`L_right` is the second-star
Laplacian zero-extended), the Kirchhoff action of `K₁` restricted to each star
(`uact_Lleft_incL`, `uact_Lright_incR`), the **addition of Kirchhoff currents at the shared
vertex** (`kirchhoff_shared`), the explicit entries of `K₁`, and its constant kernel
(`uact_K1_const`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Finite sums and operators on the union carrier -/

/-- The finite sum over the `2b + 1` union vertices. -/
def sumU (b : TreeN) (f : UV b → QStar) : QStar :=
  f UV.left + sumC b (fun d => f (UV.mid d)) + sumC b (fun d => f (UV.right d))

theorem sumU_congr {f g : UV b → QStar} (h : ∀ x, f x = g x) : sumU b f = sumU b g := by
  unfold sumU
  rw [h UV.left, sumC_congr (fun d => h (UV.mid d)), sumC_congr (fun d => h (UV.right d))]

theorem sumU_add (f g : UV b → QStar) : sumU b (fun x => f x + g x) = sumU b f + sumU b g := by
  unfold sumU
  show f UV.left + g UV.left + _ + _ = _
  rw [sumC_add, sumC_add, add_add_add_comm (f UV.left), add_add_add_comm]

theorem sumU_neg (f : UV b → QStar) : sumU b (fun x => -f x) = -sumU b f := by
  unfold sumU
  rw [sumC_neg, sumC_neg, neg_add, neg_add]

theorem sumU_sub (f g : UV b → QStar) : sumU b (fun x => f x + -g x) = sumU b f + -sumU b g := by
  have e := sumU_add f (fun x => -g x)
  rw [sumU_neg] at e
  exact e

theorem sumU_mul_left (a : QStar) (f : UV b → QStar) :
    sumU b (fun x => a * f x) = a * sumU b f := by
  unfold sumU
  rw [sumC_mul_left, sumC_mul_left, left_distrib, left_distrib]

theorem sumU_eq_zero {f : UV b → QStar} (h : ∀ x, f x = 𝟘) : sumU b f = 𝟘 := by
  unfold sumU
  rw [h UV.left, sumC_eq_zero (fun d => h (UV.mid d)), sumC_eq_zero (fun d => h (UV.right d)),
    add_zero, add_zero]

/-- A sum over children vanishing off `c` is its value at `c`. -/
theorem sumC_single {g : Child b → QStar} (c : Child b) (h : ∀ d, d ≠ c → g d = 𝟘) :
    sumC b g = g c := by
  have e : ∀ d, g d = delta c (g c) d := fun d =>
    delta_cases c d (fun t => g d = t) (g c) (fun hd => by rw [hd]) (fun hd => h d hd)
  rw [sumC_congr e]
  exact sumC_delta b c (g c)

/-- Operators on the union carrier. -/
abbrev UOp (b : TreeN) : Type := UV b → UV b → QStar

def umul (X Y : UOp b) : UOp b := fun x y => sumU b (fun z => X x z * Y z y)

/-- The commutator `[X, Y] = XY − YX` on the union carrier. -/
def ucomm (X Y : UOp b) : UOp b := fun x y => umul X Y x y + -umul Y X x y

def UIsSymm (X : UOp b) : Prop := ∀ x y, X x y = X y x

def UIsSkew (X : UOp b) : Prop := ∀ x y, X x y = -X y x

def UIsZero (X : UOp b) : Prop := ∀ x y, X x y = 𝟘

/-- The action of a union operator on a potential. -/
def uact (X : UOp b) (U : UV b → QStar) : UV b → QStar := fun x => sumU b (fun y => X x y * U y)

theorem umul_symm {X Y : UOp b} (hX : UIsSymm X) (hY : UIsSymm Y) (x y : UV b) :
    umul Y X x y = umul X Y y x :=
  sumU_congr fun z => by rw [hY x z, hX z y, mul_comm]

/-- **The commutator of symmetric union operators is skew-symmetric.** -/
theorem ucomm_skew {X Y : UOp b} (hX : UIsSymm X) (hY : UIsSymm Y) : UIsSkew (ucomm X Y) := by
  intro x y
  unfold ucomm
  rw [umul_symm hX hY x y, umul_symm hY hX x y, neg_sub_eq]

/-! ## Incidence vectors of union edges -/

/-- The signed incidence vector of a union edge. -/
def inc (c : Child b) : UE b → UV b → QStar
  | UE.l _, UV.left => -𝟙
  | UE.l d, UV.mid e => delta d 𝟙 e
  | UE.l _, UV.right _ => 𝟘
  | UE.r _, UV.left => 𝟘
  | UE.r _, UV.mid e => -delta c 𝟙 e
  | UE.r d, UV.right e => delta d 𝟙 e

theorem inc_head (c : Child b) (e : UE b) : inc c e (UE.head e) = 𝟙 := by
  cases e with
  | l d => exact delta_self d 𝟙
  | r d => exact delta_self d 𝟙

theorem inc_tail (c : Child b) (e : UE b) : inc c e (UE.tail c e) = -𝟙 := by
  cases e with
  | l d => rfl
  | r d =>
    show -delta c 𝟙 c = -𝟙
    rw [delta_self]

theorem inc_other (c : Child b) (e : UE b) (x : UV b) (h1 : x ≠ UE.head e)
    (h2 : x ≠ UE.tail c e) : inc c e x = 𝟘 := by
  cases e with
  | l d =>
    cases x with
    | left => exact absurd rfl h2
    | mid e' => exact delta_ne 𝟙 (fun h => h1 (by rw [h]; rfl))
    | right e' => rfl
  | r d =>
    cases x with
    | left => rfl
    | mid e' =>
      show -delta c 𝟙 e' = 𝟘
      rw [delta_ne 𝟙 (fun h => h2 (by rw [h]; rfl)), neg_zero]
    | right e' => exact delta_ne 𝟙 (fun h => h1 (by rw [h]; rfl))

/-! ## Edge Laplacians -/

/-- Finite sum over the union edges. -/
def sumE (b : TreeN) (f : UE b → QStar) : QStar :=
  sumC b (fun d => f (UE.l d)) + sumC b (fun d => f (UE.r d))

/-- The Laplacian of a selection `S` of union edges, each of conductance `1`. -/
def eLap (c : Child b) (S : UE b → Bool) : UOp b := fun x y =>
  sumE b (fun e => ind (S e) * (conductance * (inc c e x * inc c e y)))

/-- `K₁`: the Laplacian of the entire two-star network. -/
def K1 (c : Child b) : UOp b := eLap c (fun _ => true)

/-- The Laplacian of the edges of the first star (centered at `v`). -/
def Lleft (c : Child b) : UOp b := eLap c UE.isLeft

/-- The Laplacian of the edges of the second star (centered at `w = c :: v`). -/
def Lright (c : Child b) : UOp b := eLap c (fun e => !UE.isLeft e)

theorem sum2_congr {A B A' B' : Child b → QStar} (h1 : ∀ d, A d = A' d) (h2 : ∀ d, B d = B' d) :
    sumC b A + sumC b B = sumC b A' + sumC b B' := by
  rw [sumC_congr h1, sumC_congr h2]

theorem eLap_symm (c : Child b) (S : UE b → Bool) : UIsSymm (eLap c S) := fun _ _ =>
  sum2_congr (fun d => congrArg (fun t => ind (S (UE.l d)) * (conductance * t)) (mul_comm _ _))
    (fun d => congrArg (fun t => ind (S (UE.r d)) * (conductance * t)) (mul_comm _ _))

theorem K1_symm (c : Child b) : UIsSymm (K1 c) := eLap_symm c _

theorem K1_eq (c : Child b) (x y : UV b) : K1 c x y =
    sumC b (fun d => inc c (UE.l d) x * inc c (UE.l d) y) +
      sumC b (fun d => inc c (UE.r d) x * inc c (UE.r d) y) :=
  sum2_congr (fun _ => (one_mul _).trans (one_mul _)) (fun _ => (one_mul _).trans (one_mul _))

theorem Lleft_eq (c : Child b) (x y : UV b) :
    Lleft c x y = sumC b (fun d => inc c (UE.l d) x * inc c (UE.l d) y) := by
  have h := sum2_congr (b := b)
    (A := fun d => ind (UE.isLeft (UE.l d)) * (conductance * (inc c (UE.l d) x * inc c (UE.l d) y)))
    (B := fun d => ind (UE.isLeft (UE.r d)) * (conductance * (inc c (UE.r d) x * inc c (UE.r d) y)))
    (A' := fun d => inc c (UE.l d) x * inc c (UE.l d) y) (B' := fun _ => 𝟘)
    (fun _ => (one_mul _).trans (one_mul _)) (fun _ => zero_mul _)
  rw [sumC_zero, add_zero] at h
  exact h

theorem Lright_eq (c : Child b) (x y : UV b) :
    Lright c x y = sumC b (fun d => inc c (UE.r d) x * inc c (UE.r d) y) := by
  have h := sum2_congr (b := b)
    (A := fun d => ind (!UE.isLeft (UE.l d)) * (conductance * (inc c (UE.l d) x * inc c (UE.l d) y)))
    (B := fun d => ind (!UE.isLeft (UE.r d)) * (conductance * (inc c (UE.r d) x * inc c (UE.r d) y)))
    (A' := fun _ => 𝟘) (B' := fun d => inc c (UE.r d) x * inc c (UE.r d) y)
    (fun _ => zero_mul _) (fun _ => (one_mul _).trans (one_mul _))
  rw [sumC_zero, zero_add] at h
  exact h

/-- **`K₁ = L_left + L_right`**: the network Laplacian is the sum of the two star Laplacians,
with the shared vertex identified and every edge counted exactly once. -/
theorem K1_eq_add (c : Child b) (x y : UV b) : K1 c x y = Lleft c x y + Lright c x y := by
  rw [K1_eq, Lleft_eq, Lright_eq]

/-! ## Elementary sums -/

theorem sum_delta_one (e : Child b) : sumC b (fun d => delta d (𝟙 : QStar) e) = 𝟙 :=
  sumC_delta' b (fun _ => 𝟙) e

theorem sum_delta_delta (d' e : Child b) :
    sumC b (fun d => delta d (𝟙 : QStar) d' * delta d 𝟙 e) = delta e 𝟙 d' := by
  rw [sumC_delta_mul' d' (fun d => delta d (𝟙 : QStar) e)]
  exact delta_comm e d'

theorem sum_zero_mul (f : Child b → QStar) : sumC b (fun d => 𝟘 * f d) = 𝟘 :=
  sumC_eq_zero fun d => zero_mul (f d)

theorem sum_mul_zero (f : Child b → QStar) : sumC b (fun d => f d * 𝟘) = 𝟘 :=
  sumC_eq_zero fun d => mul_zero (f d)

theorem sum_negone_mul (f : Child b → QStar) : sumC b (fun d => -𝟙 * f d) = -sumC b f := by
  rw [sumC_congr (g := fun d => -f d) (fun d => by rw [neg_mul, one_mul]), sumC_neg]

theorem sum_mul_negone (f : Child b → QStar) : sumC b (fun d => f d * -𝟙) = -sumC b f := by
  rw [sumC_congr (g := fun d => -f d) (fun d => by rw [mul_neg, mul_one]), sumC_neg]

/-! ## Explicit entries of `K₁` -/

theorem K1_ll (c : Child b) : K1 c UV.left UV.left = natCast b := by
  rw [K1_eq]
  show sumC b (fun _ => -𝟙 * -𝟙) + sumC b (fun _ => 𝟘 * 𝟘) = _
  rw [sumC_const, sumC_const, neg_mul_neg, mul_one, mul_zero, mul_zero, add_zero, mul_one]

theorem K1_lm (c e : Child b) : K1 c UV.left (UV.mid e) = -𝟙 := by
  rw [K1_eq]
  show sumC b (fun d => -𝟙 * delta d 𝟙 e) + sumC b (fun _ => 𝟘 * -delta c 𝟙 e) = _
  rw [sum_negone_mul, sum_delta_one, sumC_const, zero_mul, mul_zero, add_zero]

theorem K1_lr (c e : Child b) : K1 c UV.left (UV.right e) = 𝟘 := by
  rw [K1_eq]
  show sumC b (fun _ => -𝟙 * 𝟘) + sumC b (fun d => 𝟘 * delta d 𝟙 e) = _
  rw [sumC_const, sum_zero_mul, mul_zero, mul_zero, add_zero]

theorem K1_mm (c d' e : Child b) : K1 c (UV.mid d') (UV.mid e) =
    delta e 𝟙 d' + natCast b * (delta c 𝟙 d' * delta c 𝟙 e) := by
  rw [K1_eq]
  show sumC b (fun d => delta d 𝟙 d' * delta d 𝟙 e) +
    sumC b (fun _ => -delta c 𝟙 d' * -delta c 𝟙 e) = _
  rw [sum_delta_delta, sumC_const, neg_mul_neg]

theorem K1_mr (c d' e : Child b) : K1 c (UV.mid d') (UV.right e) = -delta c 𝟙 d' := by
  rw [K1_eq]
  show sumC b (fun d => delta d 𝟙 d' * 𝟘) + sumC b (fun d => -delta c 𝟙 d' * delta d 𝟙 e) = _
  rw [sum_mul_zero, sumC_mul_left, sum_delta_one, mul_one, zero_add]

theorem K1_rr (c d' e : Child b) : K1 c (UV.right d') (UV.right e) = delta e 𝟙 d' := by
  rw [K1_eq]
  show sumC b (fun _ => 𝟘 * 𝟘) + sumC b (fun d => delta d 𝟙 d' * delta d 𝟙 e) = _
  rw [sumC_const, mul_zero, mul_zero, zero_add, sum_delta_delta]

theorem K1_ml (c e : Child b) : K1 c (UV.mid e) UV.left = -𝟙 := by
  rw [K1_symm]; exact K1_lm c e

theorem K1_rl (c e : Child b) : K1 c (UV.right e) UV.left = 𝟘 := by
  rw [K1_symm]; exact K1_lr c e

theorem K1_rm (c d' e : Child b) : K1 c (UV.right e) (UV.mid d') = -delta c 𝟙 d' := by
  rw [K1_symm]; exact K1_mr c d' e

/-! ## `K₀`: the first-star Kirchhoff matrix zero-extended to the union -/

/-- Union address ↦ local address in the first star (`none` outside it). -/
def pullL : UV b → Option (LV b)
  | UV.left => some LV.center
  | UV.mid d => some (LV.leaf d)
  | UV.right _ => none

/-- Zero extension of a local operator along a partial address map. -/
def zext (M : Op b) (p : UV b → Option (LV b)) : UOp b := fun x y =>
  match p x with
  | none => 𝟘
  | some a =>
    match p y with
    | none => 𝟘
    | some a' => M a a'

/-- `K₀`: the outward-star Laplacian of the star at `v`, zero-extended to the union carrier. -/
def K0 : UOp b := zext lapMat pullL

theorem pullL_incL (a : LV b) : pullL (incL a) = some a := by
  cases a <;> rfl

theorem K0_incL (a a' : LV b) : K0 (incL a) (incL a') = lapMat a a' := by
  cases a <;> cases a' <;> rfl

theorem K0_right_row (d : Child b) (y : UV b) : K0 (UV.right d) y = 𝟘 := by
  cases y <;> rfl

theorem K0_right_col (d : Child b) (x : UV b) : K0 x (UV.right d) = 𝟘 := by
  cases x <;> rfl

/-- **`K₀ = L_left`**: the zero-extended outward-star matrix is the Laplacian of the first-star
edges in the union. -/
theorem K0_eq_Lleft (c : Child b) (x y : UV b) : K0 x y = Lleft c x y := by
  rw [Lleft_eq]
  cases x with
  | left =>
    cases y with
    | left =>
      show lapMat LV.center LV.center = sumC b (fun _ => -𝟙 * -𝟙)
      rw [lapMat_center_center, sumC_const, neg_mul_neg, mul_one, mul_one]
    | mid e =>
      show lapMat LV.center (LV.leaf e) = sumC b (fun d => -𝟙 * delta d 𝟙 e)
      rw [lapMat_center_leaf, sum_negone_mul, sum_delta_one]
    | right e =>
      show (𝟘 : QStar) = sumC b (fun _ => -𝟙 * 𝟘)
      rw [sum_mul_zero]
  | mid d' =>
    cases y with
    | left =>
      show lapMat (LV.leaf d') LV.center = sumC b (fun d => delta d 𝟙 d' * -𝟙)
      rw [lapMat_leaf_center, sum_mul_negone, sum_delta_one]
    | mid e =>
      show lapMat (LV.leaf d') (LV.leaf e) = sumC b (fun d => delta d 𝟙 d' * delta d 𝟙 e)
      rw [lapMat_leaf_leaf, sum_delta_delta]
    | right e =>
      show (𝟘 : QStar) = sumC b (fun d => delta d 𝟙 d' * 𝟘)
      rw [sum_mul_zero]
  | right d' =>
    show (𝟘 : QStar) = sumC b (fun _ => 𝟘 * inc c (UE.l _) y)
    rw [sum_zero_mul]

theorem K0_symm : UIsSymm (K0 (b := b)) := by
  intro x y
  cases x with
  | left =>
    cases y with
    | left => rfl
    | mid e =>
      show lapMat LV.center (LV.leaf e) = lapMat (LV.leaf e) LV.center
      rw [lapMat_center_leaf, lapMat_leaf_center]
    | right e => rfl
  | mid d =>
    cases y with
    | left =>
      show lapMat (LV.leaf d) LV.center = lapMat LV.center (LV.leaf d)
      rw [lapMat_center_leaf, lapMat_leaf_center]
    | mid e =>
      show lapMat (LV.leaf d) (LV.leaf e) = lapMat (LV.leaf e) (LV.leaf d)
      rw [lapMat_leaf_leaf, lapMat_leaf_leaf]
      exact delta_comm d e
    | right e => rfl
  | right d => rw [K0_right_row, K0_right_col]

/-! ## `L_right`: the second-star Kirchhoff matrix zero-extended -/

/-- On the addresses of the second star, `L_right` is its outward-star Kirchhoff matrix. -/
theorem Lright_incR (c : Child b) (a a' : LV b) : Lright c (incR c a) (incR c a') = lapMat a a' := by
  rw [Lright_eq]
  cases a with
  | center =>
    cases a' with
    | center =>
      show sumC b (fun _ => -delta c 𝟙 c * -delta c 𝟙 c) = lapMat LV.center LV.center
      rw [lapMat_center_center, sumC_const, delta_self, neg_mul_neg, mul_one, mul_one]
    | leaf e =>
      show sumC b (fun d => -delta c 𝟙 c * delta d 𝟙 e) = lapMat LV.center (LV.leaf e)
      rw [lapMat_center_leaf, sumC_mul_left, sum_delta_one, delta_self, mul_one]
  | leaf d' =>
    cases a' with
    | center =>
      show sumC b (fun d => delta d 𝟙 d' * -delta c 𝟙 c) = lapMat (LV.leaf d') LV.center
      rw [lapMat_leaf_center, sumC_mul_right, sum_delta_one, delta_self, one_mul]
    | leaf e =>
      show sumC b (fun d => delta d 𝟙 d' * delta d 𝟙 e) = lapMat (LV.leaf d') (LV.leaf e)
      rw [lapMat_leaf_leaf, sum_delta_delta]

theorem inc_r_outside (c : Child b) (x : UV b) (hx : ∀ a, incR c a ≠ x) (d : Child b) :
    inc c (UE.r d) x = 𝟘 := by
  cases x with
  | left => rfl
  | mid e =>
    show -delta c 𝟙 e = 𝟘
    rw [delta_ne 𝟙 (fun h => hx LV.center (by rw [h]; rfl)), neg_zero]
  | right e => exact absurd rfl (hx (LV.leaf e))

/-- Off the addresses of the second star, `L_right` vanishes (zero extension). -/
theorem Lright_outside (c : Child b) (x : UV b) (hx : ∀ a, incR c a ≠ x) (y : UV b) :
    Lright c x y = 𝟘 ∧ Lright c y x = 𝟘 := by
  rw [Lright_eq, Lright_eq]
  exact ⟨sumC_eq_zero fun d => by rw [inc_r_outside c x hx d, zero_mul],
    sumC_eq_zero fun d => by rw [inc_r_outside c x hx d, mul_zero]⟩

theorem Lleft_right (c d : Child b) (y : UV b) : Lleft c (UV.right d) y = 𝟘 := by
  rw [← K0_eq_Lleft]
  exact K0_right_row d y

/-! ## Kirchhoff action on each star and current addition at the shared vertex -/

/-- A union sum of a function vanishing on the second-star leaves is a first-star sum. -/
theorem sumU_of_left {f : UV b → QStar} (h : ∀ d, f (UV.right d) = 𝟘) :
    sumU b f = sumV b (fun a => f (incL a)) := by
  unfold sumU
  rw [sumC_eq_zero h, add_zero]
  rfl

/-- A union sum of a function vanishing off the second star is a second-star sum. -/
theorem sumU_of_right (c : Child b) {f : UV b → QStar} (h : ∀ x, (∀ a, incR c a ≠ x) → f x = 𝟘) :
    sumU b f = sumV b (fun a => f (incR c a)) := by
  unfold sumU
  rw [h UV.left (fun a => by cases a <;> exact (fun e => nomatch e)), zero_add,
    sumC_single c (fun d hd => h (UV.mid d) (fun a => by
      cases a with
      | center => exact fun e => hd (by injection e with e'; exact e'.symm)
      | leaf _ => exact fun e => nomatch e))]
  rfl

/-- The first-star part of the union Kirchhoff operator is the outward-star operator `lap`. -/
theorem uact_Lleft_incL (c : Child b) (U : UV b → QStar) (a : LV b) :
    uact (Lleft c) U (incL a) = lap (fun a' => U (incL a')) a := by
  rw [lap_eq_lapMat]
  unfold uact
  rw [sumU_of_left (fun d => by rw [← K0_eq_Lleft, K0_right_col, zero_mul])]
  exact sumV_congr fun a' => by rw [← K0_eq_Lleft, K0_incL]

/-- The second-star part of the union Kirchhoff operator is the outward-star operator `lap`. -/
theorem uact_Lright_incR (c : Child b) (U : UV b → QStar) (a : LV b) :
    uact (Lright c) U (incR c a) = lap (fun a' => U (incR c a')) a := by
  rw [lap_eq_lapMat]
  unfold uact
  rw [sumU_of_right c (fun x hx => by rw [(Lright_outside c x hx _).2, zero_mul])]
  exact sumV_congr fun a' => by rw [Lright_incR]

theorem uact_Lleft_right (c d : Child b) (U : UV b → QStar) : uact (Lleft c) U (UV.right d) = 𝟘 :=
  sumU_eq_zero fun y => by rw [Lleft_right, zero_mul]

theorem uact_Lright_outside (c : Child b) (U : UV b → QStar) (x : UV b) (hx : ∀ a, incR c a ≠ x) :
    uact (Lright c) U x = 𝟘 :=
  sumU_eq_zero fun y => by rw [(Lright_outside c x hx y).1, zero_mul]

theorem uact_K1 (c : Child b) (U : UV b → QStar) (x : UV b) :
    uact (K1 c) U x = uact (Lleft c) U x + uact (Lright c) U x := by
  unfold uact
  rw [← sumU_add]
  exact sumU_congr fun y => by rw [K1_eq_add, right_distrib]

/-- Potentials of the two stars agree at the shared vertex: both restrictions read `U(w)`. -/
theorem potentials_agree (c : Child b) (U : UV b → QStar) :
    (fun a => U (incL a)) (LV.leaf c) = (fun a => U (incR c a)) LV.center := rfl

/-- **Kirchhoff currents add at the shared vertex `w`**: the net current of the network at `w`
is the leaf current of the first star at `c` plus the center current of the second star. -/
theorem kirchhoff_shared (c : Child b) (U : UV b → QStar) :
    uact (K1 c) U (shared c) =
      lap (fun a => U (incL a)) (LV.leaf c) + lap (fun a => U (incR c a)) LV.center := by
  rw [uact_K1]
  show uact (Lleft c) U (incL (LV.leaf c)) + uact (Lright c) U (incR c LV.center) = _
  rw [uact_Lleft_incL, uact_Lright_incR]

/-- **Constants are in the kernel of `K₁`** (zero row sums). -/
theorem uact_K1_const (c : Child b) (t : QStar) (x : UV b) : uact (K1 c) (fun _ => t) x = 𝟘 := by
  rw [uact_K1]
  cases x with
  | left =>
    rw [uact_Lright_outside c _ UV.left (fun a => by cases a <;> exact (fun e => nomatch e)),
      add_zero]
    exact (uact_Lleft_incL c _ LV.center).trans (lap_const t LV.center)
  | mid d =>
    show uact (Lleft c) _ (incL (LV.leaf d)) + _ = _
    rw [uact_Lleft_incL c _ (LV.leaf d), lap_const t]
    rw [zero_add]
    match Child.decEq d c with
    | isTrue h =>
      rw [h]
      exact (uact_Lright_incR c _ LV.center).trans (lap_const t LV.center)
    | isFalse h =>
      exact uact_Lright_outside c _ (UV.mid d) (fun a => by
        cases a with
        | center => exact fun e => h (by injection e with e'; exact e'.symm)
        | leaf _ => exact fun e => nomatch e)
  | right d =>
    rw [uact_Lleft_right, zero_add]
    exact (uact_Lright_incR c _ (LV.leaf d)).trans (lap_const t (LV.leaf d))

end LocalStar
end
