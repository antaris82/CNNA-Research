module

public import LocalStar.Transitions
public import LocalStar.TwoStarComm

@[expose] public section

/-!
# Part V — transport and obstruction between local transitions and composed-star commutators

**Common carrier.**  The union carrier `UV b` of the two adjacent stars at `v` and `w = c :: v`
(`TwoStar`).  The first local star sits inside it through `F = incL`; the transport of a local
operator is its zero extension `tr X = F X Fᵀ` (`tr`, an instance of the existing `zext`).

**Transport theorem** (conditional, proved):
* `tr_incL`, `tr_right_row`, `tr_right_col`: `tr X` is supported on the first star;
* `tr_mul`, `tr_comm`: `tr (XY) = tr X · tr Y`, `tr [X,Y] = [tr X, tr Y]` — so the local
  transition commutators `[R_A,R_B]`, `[P_A,P_B]`, `[R_A,P_B]` are transported *exactly*, with
  rank, kernel (modulo the free second-star coordinates), image, skew symmetry and nonvanishing
  preserved (`tr_intertwine`, `tr_restrict`, `tr_zero_iff`, `tr_skew`);
* `K0_eq_tr`: the composed operator `K₀` *is* the transport of the full local response `R_all`.

**Obstructions** (proved):
* `C10_not_transport`, `C20_not_transport`: for every arity `b ≥ 1` the composed commutators
  `C₁₀ = [K₁,K₀]` and `C₂₀ = [K₂,K₀]` are not the transport of *any* local operator (they have
  nonzero entries in second-star rows);
* `C12_transport_iff`: `C₁₂ = [K₁,K₂]` is a transport iff `b = 1` (where it vanishes);
* `C10_compress_const`, `C10_compress_not_local`: even after compression to the first star
  (`compF C₁₀ = Fᵀ C₁₀ F`), the composed commutator does not annihilate the local constant
  potential (`(Fᵀ C₁₀ F 1)(c) = −b`, because `K₁ F 1 = b` at the shared vertex: the current
  leaking into the second star), whereas every commutator of local operators with zero row sums
  does (`act_comm_one`); so the compression of `C₁₀` is not any local transition commutator
  `[R_A,R_B]`, `[P_A,P_B]`, `[R_A,P_B]`, `[P_A,R_B]` (`C10_compress_not_RR`, `…_PP`, `…_RP`,
  `…_PR`).

**Interface.**  With the interface center `w` retained (`K₁`) the shared vertex is a leaf of the
first star and the center of the second; with `w` eliminated (`K₂`) its row and column vanish
(`K2_row_shared`, `K2_col_shared`), so no coordinate at `w` survives, while the global constant
remains in the kernel (`uact_K2_const`).  No canonical transfer of a longitudinal reference across
the interface is asserted.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## The transport `tr X = F X Fᵀ` -/

/-- Transport of a local operator of the first star to the union carrier. -/
def tr (X : Op b) : UOp b := zext X pullL

theorem tr_incL (X : Op b) (a a' : LV b) : tr X (incL a) (incL a') = X a a' := by
  cases a <;> cases a' <;> rfl

theorem tr_right_row (X : Op b) (d : Child b) (y : UV b) : tr X (UV.right d) y = 𝟘 := by
  cases y <;> rfl

theorem tr_right_col (X : Op b) (d : Child b) (x : UV b) : tr X x (UV.right d) = 𝟘 := by
  cases x <;> rfl

theorem K0_eq_tr_lap : ∀ x y, K0 (b := b) x y = tr lapMat x y := fun _ _ => rfl

theorem card_all : card (K := QStar) b (fun _ => true) = natCast b := by
  rw [card_eq_sum]
  exact sumC_one b

/-- The local star Laplacian is the center-retained response of the full selection. -/
theorem lapMat_eq_respR_all (u w : LV b) : lapMat u w = respR (fun _ => true) u w := by
  cases u with
  | center =>
    cases w with
    | center => rw [lapMat_center_center]; exact card_all.symm
    | leaf j => rw [lapMat_center_leaf]; rfl
  | leaf i =>
    cases w with
    | center => rw [lapMat_leaf_center]; rfl
    | leaf j => rw [lapMat_leaf_leaf]; exact (one_mul _).symm

/-- Congruence of the transport in the local operator. -/
theorem tr_congr {X Y : Op b} (h : ∀ a a', X a a' = Y a a') (x y : UV b) : tr X x y = tr Y x y := by
  cases x <;> cases y <;> first | rfl | exact h _ _

/-- **`K₀` is the transport of the full local response `R_all`.** -/
theorem K0_eq_tr (x y : UV b) : K0 x y = tr (respR (fun _ => true)) x y :=
  tr_congr lapMat_eq_respR_all x y

theorem sumU_tr_left (X : Op b) (g : UV b → QStar) (a : LV b) :
    sumU b (fun z => tr X (incL a) z * g z) = sumV b (fun a' => X a a' * g (incL a')) := by
  rw [sumU_of_left (fun d => by rw [tr_right_col, zero_mul])]
  exact sumV_congr fun a' => by rw [tr_incL]

theorem tr_mul_incL (X Y : Op b) (a a' : LV b) :
    umul (tr X) (tr Y) (incL a) (incL a') = opMul X Y a a' := by
  show sumU b (fun z => tr X (incL a) z * tr Y z (incL a')) = _
  rw [sumU_tr_left]
  exact sumV_congr fun w => by rw [tr_incL]

/-- **Multiplicativity**: `tr X · tr Y = tr (XY)`. -/
theorem tr_mul (X Y : Op b) (x y : UV b) : umul (tr X) (tr Y) x y = tr (opMul X Y) x y := by
  cases x with
  | right d =>
    rw [tr_right_row]
    exact sumU_eq_zero fun z => by rw [tr_right_row, zero_mul]
  | left =>
    cases y with
    | right d => rw [tr_right_col]; exact sumU_eq_zero fun z => by rw [tr_right_col, mul_zero]
    | left => exact tr_mul_incL X Y LV.center LV.center
    | mid e => exact tr_mul_incL X Y LV.center (LV.leaf e)
  | mid d =>
    cases y with
    | right e => rw [tr_right_col]; exact sumU_eq_zero fun z => by rw [tr_right_col, mul_zero]
    | left => exact tr_mul_incL X Y (LV.leaf d) LV.center
    | mid e => exact tr_mul_incL X Y (LV.leaf d) (LV.leaf e)

/-- **Commutators are transported**: `[tr X, tr Y] = tr [X, Y]`. -/
theorem tr_comm (X Y : Op b) (x y : UV b) : ucomm (tr X) (tr Y) x y = tr (comm X Y) x y := by
  show umul (tr X) (tr Y) x y + -umul (tr Y) (tr X) x y = _
  rw [tr_mul, tr_mul]
  cases x with
  | right d => rw [tr_right_row, tr_right_row, tr_right_row, neg_zero, add_zero]
  | left =>
    cases y with
    | right e => rw [tr_right_col, tr_right_col, tr_right_col, neg_zero, add_zero]
    | left => rfl
    | mid e => rfl
  | mid d =>
    cases y with
    | right e => rw [tr_right_col, tr_right_col, tr_right_col, neg_zero, add_zero]
    | left => rfl
    | mid e => rfl

/-- Intertwining on potentials: `(tr X) g` at `F a` is `X (Fᵀ g)` at `a`. -/
theorem tr_intertwine (X : Op b) (g : UV b → QStar) (a : LV b) :
    uact (tr X) g (incL a) = act X (fun a' => g (incL a')) a :=
  sumU_tr_left X g a

/-- `tr X` acts by zero on the second-star leaves. -/
theorem tr_restrict (X : Op b) (g : UV b → QStar) (d : Child b) : uact (tr X) g (UV.right d) = 𝟘 :=
  sumU_eq_zero fun z => by rw [tr_right_row, zero_mul]

/-- The transport is faithful: `tr X = 0` iff `X = 0`. -/
theorem tr_zero_iff (X : Op b) : UIsZero (tr X) ↔ IsZeroOp X :=
  ⟨fun h a a' => (tr_incL X a a').symm.trans (h _ _), fun h x y => by
    cases x with
    | right d => exact tr_right_row X d y
    | left =>
      cases y with
      | right e => exact tr_right_col X e _
      | left => exact h LV.center LV.center
      | mid e => exact h LV.center (LV.leaf e)
    | mid d =>
      cases y with
      | right e => exact tr_right_col X e _
      | left => exact h (LV.leaf d) LV.center
      | mid e => exact h (LV.leaf d) (LV.leaf e)⟩

theorem tr_skew {X : Op b} (h : IsSkew X) : UIsSkew (tr X) := fun x y => by
  cases x with
  | right d => rw [tr_right_row, tr_right_col, neg_zero]
  | left =>
    cases y with
    | right e => rw [tr_right_col, tr_right_row, neg_zero]
    | left => exact h _ _
    | mid e => exact h _ _
  | mid d =>
    cases y with
    | right e => rw [tr_right_col, tr_right_row, neg_zero]
    | left => exact h _ _
    | mid e => exact h _ _

/-- **Transport of the local transition commutators**: every local commutator `[X, Y]` (in
particular `[R_A,R_B]`, `[P_A,P_B]`, `[R_A,P_B]`) is realized exactly on the union carrier as
`[tr X, tr Y]`, nonzero iff the local one is. -/
theorem local_comm_transport (X Y : Op b) :
    (∀ x y, ucomm (tr X) (tr Y) x y = tr (comm X Y) x y) ∧
      (UIsZero (ucomm (tr X) (tr Y)) ↔ IsZeroOp (comm X Y)) :=
  ⟨tr_comm X Y, ⟨fun h => (tr_zero_iff _).mp fun x y => (tr_comm X Y x y).symm.trans (h x y),
    fun h x y => (tr_comm X Y x y).trans ((tr_zero_iff _).mpr h x y)⟩⟩

/-! ## Obstructions: the composed commutators are not transports -/

/-- **`C₁₀` is not the transport of any local operator** (every arity with a child `c`). -/
theorem C10_not_transport (c : Child b) : ¬ ∃ X : Op b, ∀ x y, C10 c x y = tr X x y := by
  intro ⟨X, hX⟩
  have e := hX (UV.right c) UV.left
  rw [C10_entry, tr_right_row] at e
  exact one_ne_zero' e

/-- **`C₂₀` is not the transport of any local operator.** -/
theorem C20_not_transport (c : Child b) : ¬ ∃ X : Op b, ∀ x y, C20 c x y = tr X x y := by
  intro ⟨X, hX⟩
  have e := hX (UV.right c) UV.left
  rw [C20_entry, tr_right_row] at e
  have h' : inv (natCast (K := QStar) (TreeN.succ b)) * natCast b = 𝟘 := by
    rw [← neg_neg (inv (natCast (K := QStar) (TreeN.succ b)) * natCast b), e, neg_zero]
  exact mul_ne_zero' (inv_ne_zero' (natCast_succ_ne_zero b))
    (natCast_ne_zero_of_pos (child_pos c)) h'

/-- **`C₁₂` is a transport iff `b = 1`** (exactly when it vanishes). -/
theorem C12_transport_iff (c : Child b) :
    (∃ X : Op b, ∀ x y, C12 c x y = tr X x y) ↔ b = TreeN.one := by
  constructor
  · intro ⟨X, hX⟩
    cases child_cases c with
    | inl h => exact h
    | inr h =>
      exfalso
      obtain ⟨e, he⟩ := exists_other c h
      have e1 := hX (UV.right c) (UV.mid e)
      rw [C12_entry he, tr_right_row] at e1
      apply inv_ne_zero' (natCast_succ_ne_zero (K := QStar) b)
      rw [← neg_neg (inv (natCast (K := QStar) (TreeN.succ b))), e1, neg_zero]
  · intro h
    subst h
    exact ⟨fun _ _ => 𝟘, fun x y => (C12_zero_one c x y).trans (by cases x <;> cases y <;> rfl)⟩

/-! ## Compression of `C₁₀` to the first star -/

theorem sumU_sumC_swap (h : UV b → Child b → QStar) :
    sumU b (fun x => sumC b (fun d => h x d)) = sumC b (fun d => sumU b (fun x => h x d)) := by
  show sumC b (fun d => h UV.left d) + sumC b (fun i => sumC b (fun d => h (UV.mid i) d)) +
    sumC b (fun i => sumC b (fun d => h (UV.right i) d)) = _
  rw [sumC_swap b b (fun i d => h (UV.mid i) d), sumC_swap b b (fun i d => h (UV.right i) d),
    ← sumC_add, ← sumC_add]
  rfl

theorem sumU_swap (g : UV b → UV b → QStar) :
    sumU b (fun x => sumU b (fun y => g x y)) = sumU b (fun y => sumU b (fun x => g x y)) := by
  have h1 := sumU_add (fun x => g x UV.left + sumC b (fun d => g x (UV.mid d)))
    (fun x => sumC b (fun d => g x (UV.right d)))
  have h2 := sumU_add (fun x => g x UV.left) (fun x => sumC b (fun d => g x (UV.mid d)))
  rw [h2, sumU_sumC_swap (fun x d => g x (UV.mid d)),
    sumU_sumC_swap (fun x d => g x (UV.right d))] at h1
  exact h1

theorem uact_umul (X Y : UOp b) (g : UV b → QStar) (x : UV b) :
    uact (umul X Y) g x = uact X (uact Y g) x := by
  show sumU b (fun y => sumU b (fun z => X x z * Y z y) * g y) =
    sumU b (fun z => X x z * sumU b (fun y => Y z y * g y))
  rw [sumU_congr (fun y => (sumU_mul_right (g y) (fun z => X x z * Y z y)).symm), sumU_swap]
  exact sumU_congr fun z => by
    rw [← sumU_mul_left]
    exact sumU_congr fun y => by rw [mul_assoc]

theorem uact_ucomm (X Y : UOp b) (g : UV b → QStar) (x : UV b) :
    uact (ucomm X Y) g x = uact X (uact Y g) x + -uact Y (uact X g) x := by
  show sumU b (fun y => (umul X Y x y + -umul Y X x y) * g y) = _
  rw [sumU_congr (fun y => sub_mul (umul X Y x y) (umul Y X x y) (g y)), sumU_sub]
  rw [← uact_umul, ← uact_umul]
  rfl

/-- The indicator of the first star in the union carrier (`F 1`). -/
def oneL : UV b → QStar
  | UV.left => 𝟙
  | UV.mid _ => 𝟙
  | UV.right _ => 𝟘

theorem oneL_incL : (fun a : LV b => oneL (incL a)) = fun _ => 𝟙 :=
  funext fun a => by cases a <;> rfl

/-- `tr X` kills the first-star constant `F 1` when `X` has zero row sums. -/
theorem uact_tr_oneL (X : Op b) (hX : ∀ u, sumV b (fun w => X u w) = 𝟘) (x : UV b) :
    uact (tr X) oneL x = 𝟘 := by
  cases x with
  | right d => exact tr_restrict X oneL d
  | left =>
    exact (tr_intertwine X oneL LV.center).trans
      ((sumV_congr fun w => by cases w <;> exact mul_one _).trans (hX _))
  | mid d =>
    exact (tr_intertwine X oneL (LV.leaf d)).trans
      ((sumV_congr fun w => by cases w <;> exact mul_one _).trans (hX _))

theorem lapMat_row_sum (u : LV b) : sumV b (fun w => lapMat u w) = 𝟘 :=
  (sumV_congr fun w => lapMat_eq_respR_all u w).trans (respR_row_sum _ u)

theorem uact_K0_oneL (x : UV b) : uact K0 oneL x = 𝟘 :=
  uact_tr_oneL lapMat lapMat_row_sum x

/-- `K₁ F 1` at the first-star center vanishes. -/
theorem uact_K1_oneL_left (c : Child b) : uact (K1 c) oneL UV.left = 𝟘 := by
  rw [uact_K1, uact_Lright_outside c _ UV.left (fun a => by cases a <;> exact (fun e => nomatch e)),
    add_zero]
  show uact (Lleft c) oneL (incL LV.center) = 𝟘
  rw [uact_Lleft_incL, oneL_incL]
  exact lap_const 𝟙 LV.center

/-- `K₁ F 1` at the shared vertex is `b` (the current into the second star). -/
theorem uact_K1_oneL_shared (c : Child b) : uact (K1 c) oneL (UV.mid c) = natCast b := by
  rw [uact_K1]
  show uact (Lleft c) oneL (incL (LV.leaf c)) + uact (Lright c) oneL (incR c LV.center) = _
  rw [uact_Lleft_incL, uact_Lright_incR, oneL_incL, lap_const, zero_add, lap_center]
  show -(sumC b (fun d => (𝟘 : QStar) + -𝟙)) = _
  rw [sumC_congr (fun d => zero_add (-𝟙 : QStar)), sumC_neg, neg_neg]
  exact sumC_one b

/-- **Compression of `C₁₀` to the first star**: `(Fᵀ C₁₀ F 1)(c) = −b`. -/
theorem C10_compress_const (c : Child b) : uact (C10 c) oneL (UV.mid c) = -natCast b := by
  show uact (ucomm (K1 c) K0) oneL (UV.mid c) = _
  rw [uact_ucomm]
  have h0 : uact (K0 (b := b)) oneL = fun _ => (𝟘 : QStar) := funext uact_K0_oneL
  rw [h0, uact_K1_const, zero_add]
  show -uact (tr lapMat) (uact (K1 c) oneL) (incL (LV.leaf c)) = _
  rw [tr_intertwine]
  show -(sumV b (fun y => lapMat (LV.leaf c) y * uact (K1 c) oneL (incL y))) = _
  rw [← lap_eq_lapMat, lap_leaf]
  show -(uact (K1 c) oneL (UV.mid c) + -uact (K1 c) oneL UV.left) = _
  rw [uact_K1_oneL_shared, uact_K1_oneL_left, neg_zero, add_zero]

/-- The compression `Fᵀ M F` of a union operator to the first star. -/
def compF (M : UOp b) : Op b := fun a a' => M (incL a) (incL a')

theorem act_comp_one (M : UOp b) (a : LV b) :
    act (compF M) (fun _ => 𝟙) a = uact M oneL (incL a) := by
  show sumV b (fun w => M (incL a) (incL w) * 𝟙) = sumU b (fun y => M (incL a) y * oneL y)
  rw [sumU_of_left (fun d => mul_zero _)]
  exact sumV_congr fun w => by cases w <;> rfl

/-- A commutator of local operators with zero row sums kills the constant potential. -/
theorem act_comm_one (X Y : Op b) (hX : ∀ u, sumV b (fun w => X u w) = 𝟘)
    (hY : ∀ u, sumV b (fun w => Y u w) = 𝟘) (u : LV b) :
    act (comm X Y) (fun _ => 𝟙) u = 𝟘 := by
  have key : ∀ (P Q : Op b), (∀ x, sumV b (fun w => Q x w) = 𝟘) →
      sumV b (fun w => opMul P Q u w) = 𝟘 := fun P Q hQ => by
    show sumV b (fun w => sumV b (fun x => P u x * Q x w)) = 𝟘
    rw [sumV_swap]
    exact (sumV_congr fun x => by rw [sumV_mul_left, hQ x, mul_zero]).trans sumV_zero
  show sumV b (fun w => (opMul X Y u w + -opMul Y X u w) * 𝟙) = 𝟘
  rw [sumV_congr (fun w => mul_one (opMul X Y u w + -opMul Y X u w)), sumV_sub, key X Y hY,
    key Y X hX, neg_zero, add_zero]

/-- **The compressed `C₁₀` is not a commutator of constant-annihilating local operators**;
in particular not `[R_A,R_B]`, `[P_A,P_B]` or `[R_A,P_B]` (arity `b ≥ 1`, any child `c`). -/
theorem C10_compress_not_local (c : Child b) (X Y : Op b) (hX : ∀ u, sumV b (fun w => X u w) = 𝟘)
    (hY : ∀ u, sumV b (fun w => Y u w) = 𝟘) : ¬ ∀ a a', compF (C10 c) a a' = comm X Y a a' := by
  intro h
  have e1 := act_comp_one (C10 c) (LV.leaf c)
  rw [act_congr (fun a a' => h a a'), act_comm_one X Y hX hY] at e1
  have e2 : uact (C10 c) oneL (UV.mid c) = 𝟘 := e1.symm
  rw [C10_compress_const] at e2
  apply natCast_ne_zero_of_pos (K := QStar) (child_pos c)
  rw [← neg_neg (natCast (K := QStar) b), e2, neg_zero]

theorem C10_compress_not_RR (c : Child b) (A B : Child b → Bool) :
    ¬ ∀ a a', compF (C10 c) a a' = comm (respR A) (respR B) a a' :=
  C10_compress_not_local c _ _ (respR_row_sum A) (respR_row_sum B)

theorem C10_compress_not_PP (c : Child b) (A B : Child b → Bool) :
    ¬ ∀ a a', compF (C10 c) a a' = comm (respP A) (respP B) a a' :=
  C10_compress_not_local c _ _ (respP_row_sum A) (respP_row_sum B)

theorem C10_compress_not_RP (c : Child b) (A B : Child b → Bool) :
    ¬ ∀ a a', compF (C10 c) a a' = comm (respR A) (respP B) a a' :=
  C10_compress_not_local c _ _ (respR_row_sum A) (respP_row_sum B)

theorem C10_compress_not_PR (c : Child b) (A B : Child b → Bool) :
    ¬ ∀ a a', compF (C10 c) a a' = comm (respP A) (respR B) a a' :=
  C10_compress_not_local c _ _ (respP_row_sum A) (respR_row_sum B)

end LocalStar
end
