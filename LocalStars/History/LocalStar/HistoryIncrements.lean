module

public import LocalStar.HistoryCore

@[expose] public section

/-!
# Task 12 — Parts IV–V. Ordered response increments and second-order commutator data

Generic finite operator algebra on the existing labelled carrier `Op b = LV b → LV b → QStar`,
with the existing product `opMul`, commutator `comm`, difference `opSub` and historical sum
`sigmaC` (no second operator algebra).

**Index convention (latest first, as in `LocalHistory`).**  A history of states
`K_0, K_1, …, K_m` (chronological) is stored as `x :: l` with
`x = resp K_m`, `l = [K_{m-1}, …, K_0]`, and
`sigmaC resp x l = Σ_{i=0}^{m-1} [K_{i+1}, K_i]`.
Increments are stored latest first as well:
`incs resp x l = [D_{m-1}, …, D_0]`, `D_i = K_{i+1} − K_i`.
For a latest-first increment list `[D_{m-1}, …, D_0]`
`omegaH [D_{m-1}, …, D_0] = Σ_{0 ≤ j < i < m} [D_i, D_j]`
(each increment is commuted with the sum of all *earlier* increments; later-first sign).

Results:
* `opSumL_incs` (**B1**, telescoping) `K_m = K_0 + Σ_j D_j`, and `state_telescope` for every
  intermediate state; `step_comm_incr` `[K_{i+1}, K_i] = [D_i, K_i]`.
* **`sigmaC_increments`** (**B2**) `Σ_C(H) = [K_m, K_0] + Ω(H)` for arbitrary finite operator
  histories (no symmetry needed); `sigmaC_skew` — skew-symmetry for symmetric states.
* **`sigmaC_zero_initial`** (**B3**) `K_0 = 0 ⟹ Σ_C(H) = Ω(H)`.
* **`omega_append`** (**B4**) `Ω(A then B) = Ω(A) + Ω(B) + [Δ_B, Δ_A]`;
  `omega_split_history` — the cross term of a split history is the triangle term
  `[K_m − M, M − K_0]` of `sigmaC_refine`, which is how it relates to `sigmaC_append`.
* **`omega_exchange`** (**B5**) `Ω(…, A, B, …) = Ω(…, B, A, …) + 2[B, A]` (chronological order
  `A` then `B` on the left) and `sigmaC_exchange_incr` for states.
* **`sigmaL_reverse`** `Σ_C(reverse H) = −Σ_C(H)`; **`omega_reverse`** `Ω(reverse) = −Ω`
  (reversal of the *history*, not of child addresses).
* `omega_pairComm`, `sigmaC_pairComm` — pairwise commuting increments give `Ω = 0` and
  `Σ_C = [K_m, K_0]`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-! ## Additivity of the commutator -/

/-- The zero operator. -/
def opZero : Op b := fun _ _ => 𝟘

/-- Sum of two operators (entrywise). -/
def opAdd (X Y : Op b) : Op b := fun u w => X u w + Y u w

/-- Negative of an operator (entrywise). -/
def opNeg (X : Op b) : Op b := fun u w => -X u w

theorem opMul_add_left (X Y Z : Op b) (u w : LV b) :
    opMul (opAdd X Y) Z u w = opMul X Z u w + opMul Y Z u w := by
  show sumV b (fun x => (X u x + Y u x) * Z x w) = sumV b (fun x => X u x * Z x w) + sumV b (fun x => Y u x * Z x w)
  rw [← sumV_add]
  exact sumV_congr fun x => right_distrib _ _ _

theorem opMul_add_right (X Y Z : Op b) (u w : LV b) :
    opMul Z (opAdd X Y) u w = opMul Z X u w + opMul Z Y u w := by
  show sumV b (fun x => Z u x * (X x w + Y x w)) = sumV b (fun x => Z u x * X x w) + sumV b (fun x => Z u x * Y x w)
  rw [← sumV_add]
  exact sumV_congr fun x => left_distrib _ _ _

/-- `[X + Y, Z] = [X, Z] + [Y, Z]`. -/
theorem comm_add_left (X Y Z : Op b) (u w : LV b) :
    comm (opAdd X Y) Z u w = comm X Z u w + comm Y Z u w := by
  show opMul (opAdd X Y) Z u w + -opMul Z (opAdd X Y) u w =
    (opMul X Z u w + -opMul Z X u w) + (opMul Y Z u w + -opMul Z Y u w)
  rw [opMul_add_left, opMul_add_right, neg_add, add_add_add_comm]

/-- `[Z, X + Y] = [Z, X] + [Z, Y]`. -/
theorem comm_add_right (X Y Z : Op b) (u w : LV b) :
    comm Z (opAdd X Y) u w = comm Z X u w + comm Z Y u w := by
  rw [comm_antisymm, comm_add_left, neg_add, ← comm_antisymm, ← comm_antisymm]

theorem comm_neg_left (X Y : Op b) (u w : LV b) : comm (opNeg X) Y u w = -comm X Y u w := by
  have e : opNeg X = opSub opZero X := funext fun u => funext fun w => (zero_add _).symm
  rw [e, comm_sub_left, comm_zero_left (X := opZero) (fun _ _ => rfl) u w, zero_add]

theorem comm_neg_right (X Y : Op b) (u w : LV b) : comm X (opNeg Y) u w = -comm X Y u w := by
  rw [comm_antisymm (opNeg Y) X, comm_neg_left, ← comm_antisymm Y X]

theorem comm_neg_neg (X Y : Op b) (u w : LV b) : comm (opNeg X) (opNeg Y) u w = comm X Y u w := by
  rw [comm_neg_left, comm_neg_right, neg_neg]

theorem comm_congr_right (X : Op b) {Y Y' : Op b} (h : ∀ u w, Y u w = Y' u w) (u w : LV b) :
    comm X Y u w = comm X Y' u w := comm_congr' (fun _ _ => rfl) h u w

theorem comm_congr_left {X X' : Op b} (Y : Op b) (h : ∀ u w, X u w = X' u w) (u w : LV b) :
    comm X Y u w = comm X' Y u w := comm_congr' h (fun _ _ => rfl) u w

/-! ## Increments and the second-order observable -/

/-- Entrywise sum of a finite list of operators. -/
def opSumL : List (Op b) → Op b
  | [] => opZero
  | D :: ds => fun u w => D u w + opSumL ds u w

/-- **Ordered increments** of the history `x :: l` (latest first):
`incs resp x [y, …] = [resp x − resp y, …]`, i.e. `[D_{m-1}, …, D_0]`. -/
def incs {α : Type} (resp : α → Op b) : α → List α → List (Op b)
  | _, [] => []
  | x, y :: l => opSub (resp x) (resp y) :: incs resp y l

/-- **The ordered second-order commutator sum** of a latest-first increment list:
`omegaH [D_{m-1}, …, D_0] = Σ_{0 ≤ j < i < m} [D_i, D_j]`. -/
def omegaH : List (Op b) → Op b
  | [] => opZero
  | D :: ds => fun u w => comm D (opSumL ds) u w + omegaH ds u w

theorem opSumL_appL : (l m : List (Op b)) → (u w : LV b) →
    opSumL (appL l m) u w = opSumL l u w + opSumL m u w
  | [], _, _, _ => (zero_add _).symm
  | D :: l, m, u, w => by
    show D u w + opSumL (appL l m) u w = D u w + opSumL l u w + opSumL m u w
    rw [opSumL_appL l m u w, add_assoc]

/-- **B1. Telescoping**: `Σ_j D_j = K_m − K_0`. -/
theorem opSumL_incs {α : Type} (resp : α → Op b) : (x : α) → (l : List α) → (u w : LV b) →
    opSumL (incs resp x l) u w = resp x u w + -resp (oldest x l) u w
  | x, [], u, w => (add_neg_cancel (resp x u w)).symm
  | x, y :: l, u, w => by
    show resp x u w + -resp y u w + opSumL (incs resp y l) u w = resp x u w + -resp (oldest y l) u w
    rw [opSumL_incs resp y l u w, add_assoc, ← add_assoc (-resp y u w), neg_add_cancel, zero_add]

/-- **B1. Telescoping for the final state**: `K_m = K_0 + Σ_{j<m} D_j`. -/
theorem final_telescope {α : Type} (resp : α → Op b) (x : α) (l : List α) (u w : LV b) :
    resp x u w = resp (oldest x l) u w + opSumL (incs resp x l) u w := by
  rw [opSumL_incs, add_comm (resp x u w), ← add_assoc, add_neg_cancel, zero_add]

/-- **B1. Telescoping for every intermediate state**: if the history is `x :: appL p (y :: q)`,
then the state `y` (= `K_i`) is `K_0 + Σ_{j<i} D_j`, the increments `D_j` (`j < i`) being
`incs resp y q`, and `K_0` being the common oldest state. -/
theorem state_telescope {α : Type} (resp : α → Op b) (x : α) (p : List α) (y : α) (q : List α)
    (u w : LV b) :
    resp y u w = resp (oldest x (appL p (y :: q))) u w + opSumL (incs resp y q) u w := by
  rw [oldest_append]
  have e : oldest (oldest x p) (y :: q) = oldest y q := rfl
  rw [e]
  exact final_telescope resp y q u w

/-- **Step formula** `[K_{i+1}, K_i] = [D_i, K_i]`. -/
theorem step_comm_incr (X Y : Op b) (u w : LV b) : comm X Y u w = comm (opSub X Y) Y u w := by
  rw [comm_sub_left, comm_self Y u w, neg_zero, add_zero]

theorem central_aux (a p q o : QStar) : a + (p + q + -a + o) = p + (q + o) := by
  rw [add_right_comm (p + q) (-a) o, add_comm a, add_assoc (p + q + o), neg_add_cancel, add_zero,
    add_assoc]

/-- **B2. Central finite-history identity** (arbitrary finite operator histories, any response
map, no symmetry assumption):
`Σ_C(H) = [K_m, K_0] + Σ_{0 ≤ j < i < m} [D_i, D_j]`. -/
theorem sigmaC_increments {α : Type} (resp : α → Op b) : (x : α) → (l : List α) → (u w : LV b) →
    sigmaC resp x l u w = comm (resp x) (resp (oldest x l)) u w + omegaH (incs resp x l) u w
  | x, [], u, w => by
    show (𝟘 : QStar) = comm (resp x) (resp x) u w + 𝟘
    rw [comm_self (resp x) u w, add_zero]
  | x, y :: l, u, w => by
    show comm (resp x) (resp y) u w + sigmaC resp y l u w =
      comm (resp x) (resp (oldest y l)) u w +
        (comm (opSub (resp x) (resp y)) (opSumL (incs resp y l)) u w + omegaH (incs resp y l) u w)
    rw [sigmaC_increments resp y l u w,
      comm_congr_right (opSub (resp x) (resp y)) (opSumL_incs resp y l) u w]
    show _ = comm (resp x) (resp (oldest y l)) u w +
      (comm (opSub (resp x) (resp y)) (opSub (resp y) (resp (oldest y l))) u w + _)
    rw [comm_triangle]
    exact (central_aux _ _ _ _).symm

/-- **B3. Zero initial operator**: if `K_0 = 0` then `Σ_C(H) = Σ_{j<i} [D_i, D_j]`. -/
theorem sigmaC_zero_initial {α : Type} (resp : α → Op b) (x : α) (l : List α)
    (h0 : IsZeroOp (resp (oldest x l))) (u w : LV b) :
    sigmaC resp x l u w = omegaH (incs resp x l) u w := by
  rw [sigmaC_increments, comm_zero_right h0 u w, zero_add]

/-- Skew-symmetry of `Σ_C` when every state is symmetric. -/
theorem sigmaC_skew {α : Type} (resp : α → Op b) : (x : α) → (l : List α) →
    (∀ y, InL y (x :: l) → IsSymm (resp y)) → IsSkew (sigmaC resp x l)
  | _, [], _ => fun _ _ => neg_zero.symm
  | x, y :: l, h => fun u w => by
    show comm (resp x) (resp y) u w + sigmaC resp y l u w =
      -(comm (resp x) (resp y) w u + sigmaC resp y l w u)
    rw [comm_skew (h x (Or.inl rfl)) (h y (Or.inr (Or.inl rfl))) u w,
      sigmaC_skew resp y l (fun z hz => h z (Or.inr hz)) u w, neg_add]

/-- Skew-symmetry of `Ω` for histories of symmetric states (from B2 and `sigmaC_skew`). -/
theorem omega_skew {α : Type} (resp : α → Op b) (x : α) (l : List α)
    (h : ∀ y, InL y (x :: l) → IsSymm (resp y)) : IsSkew (omegaH (incs resp x l)) := by
  have hold : ∀ z : α, (l' : List α) → InL (oldest z l') (z :: l') := by
    intro z l'
    induction l' generalizing z with
    | nil => exact Or.inl rfl
    | cons a l' ih => exact Or.inr (ih a)
  have hK0 : IsSymm (resp (oldest x l)) := h _ (hold x l)
  intro u w
  have e1 := sigmaC_increments resp x l u w
  have e2 := sigmaC_increments resp x l w u
  have hs := sigmaC_skew resp x l h u w
  rw [e1, e2, comm_skew (h x (Or.inl rfl)) hK0 u w, neg_add] at hs
  exact add_left_cancel hs

/-! ## B4. Concatenation -/

theorem concat_aux (p q o₁ o₂ r : QStar) : p + q + (o₁ + o₂ + r) = p + o₁ + o₂ + (q + r) := by
  rw [add_assoc p o₁ o₂, add_assoc p (o₁ + o₂) (q + r), add_assoc p q, ← add_assoc (o₁ + o₂) q r,
    add_comm (o₁ + o₂) q, add_assoc q]

/-- **B4. Second-order concatenation law.**  For latest-first increment lists `Bl` (later block)
and `Al` (earlier block), the chronological concatenation "`Al` followed by `Bl`" is
`appL Bl Al` and
`Ω(Al then Bl) = Ω(Bl) + Ω(Al) + [Δ_B, Δ_A]`,  `Δ = ` sum of the block. -/
theorem omega_append : (Bl Al : List (Op b)) → (u w : LV b) →
    omegaH (appL Bl Al) u w = omegaH Bl u w + omegaH Al u w + comm (opSumL Bl) (opSumL Al) u w
  | [], Al, u, w => by
    show omegaH Al u w = 𝟘 + omegaH Al u w + comm opZero (opSumL Al) u w
    rw [comm_zero_left (X := opZero) (fun _ _ => rfl) u w, zero_add, add_zero]
  | D :: Bl, Al, u, w => by
    show comm D (opSumL (appL Bl Al)) u w + omegaH (appL Bl Al) u w =
      comm D (opSumL Bl) u w + omegaH Bl u w + omegaH Al u w +
        comm (opAdd D (opSumL Bl)) (opSumL Al) u w
    rw [comm_congr_right D (opSumL_appL Bl Al) u w]
    show comm D (opAdd (opSumL Bl) (opSumL Al)) u w + _ = _
    rw [comm_add_right, omega_append Bl Al u w, comm_add_left]
    exact concat_aux _ _ _ _ _

theorem incs_append {α : Type} (resp : α → Op b) : (x : α) → (p q : List α) →
    incs resp x (appL p q) = appL (incs resp x p) (incs resp (oldest x p) q)
  | _, [], _ => rfl
  | _, y :: p, q => congrArg (List.cons _) (incs_append resp y p q)

/-- **Split history and the relation to `sigmaC_append`.**  Cutting the history at the state
`M = oldest x p`, the cross term of the concatenation law is the triangle term
`[K_m − M, M − K_0]` (the refinement defect of `sigmaC_refine`).  Combined with B2 for the whole
history and for both parts, this is exactly equivalent to `sigmaC_append` (which has no cross
term because it uses absolute states). -/
theorem omega_split_history {α : Type} (resp : α → Op b) (x : α) (p q : List α) (u w : LV b) :
    omegaH (incs resp x (appL p q)) u w =
      omegaH (incs resp x p) u w + omegaH (incs resp (oldest x p) q) u w +
        comm (opSub (resp x) (resp (oldest x p)))
          (opSub (resp (oldest x p)) (resp (oldest (oldest x p) q))) u w := by
  rw [incs_append, omega_append,
    comm_congr' (opSumL_incs resp x p) (opSumL_incs resp (oldest x p) q) u w]
  rfl

/-! ## B5. Exchange and reversal -/

theorem exch_aux (a b0 c d e : QStar) (h : b0 = -a) :
    a + c + (d + e) = b0 + d + (c + e) + (a + a) := by
  rw [h, add_assoc (-a) d, add_comm (-a) (d + (c + e)), add_assoc (d + (c + e)), ← add_assoc (-a) a a,
    neg_add_cancel, zero_add, add_left_comm d c e, add_assoc a c, add_comm a (c + (d + e))]

/-- Local exchange of the two latest increments. -/
theorem omega_exchange_head (A B : Op b) (Q : List (Op b)) (u w : LV b) :
    omegaH (B :: A :: Q) u w = omegaH (A :: B :: Q) u w + (comm B A u w + comm B A u w) := by
  show comm B (fun u w => A u w + opSumL Q u w) u w + (comm A (opSumL Q) u w + omegaH Q u w) =
    comm A (fun u w => B u w + opSumL Q u w) u w + (comm B (opSumL Q) u w + omegaH Q u w) +
      (comm B A u w + comm B A u w)
  show comm B (opAdd A (opSumL Q)) u w + _ = comm A (opAdd B (opSumL Q)) u w + _ + _
  rw [comm_add_right, comm_add_right]
  exact exch_aux _ _ _ _ _ (comm_antisymm B A u w)

/-- **B5. Increment exchange law.**  Exchanging two neighboring increments `A, B` anywhere
(same initial and final operator): the history with chronological order `A` then `B`
(latest-first `… B :: A :: …`) exceeds the one with `B` then `A` by `2[B, A]`. -/
theorem omega_exchange (P : List (Op b)) (A B : Op b) (Q : List (Op b)) (u w : LV b) :
    omegaH (appL P (B :: A :: Q)) u w =
      omegaH (appL P (A :: B :: Q)) u w + (comm B A u w + comm B A u w) := by
  have hs : ∀ u w, opSumL (B :: A :: Q) u w = opSumL (A :: B :: Q) u w := fun u w => by
    show B u w + (A u w + opSumL Q u w) = A u w + (B u w + opSumL Q u w)
    rw [add_left_comm]
  rw [omega_append, omega_append, omega_exchange_head, comm_congr_right (opSumL P) hs u w,
    ← add_assoc, add_right_comm _ (comm B A u w + comm B A u w)]

/-- **Exchange for operator states** (via B2): two histories with the same initial and final
states whose increment lists differ by exchanging two neighbors differ in `Σ_C` by `2[B, A]`. -/
theorem sigmaC_exchange_incr {α : Type} (resp : α → Op b) (x₁ : α) (l₁ : List α) (x₂ : α)
    (l₂ : List α) (hx : resp x₁ = resp x₂) (h0 : resp (oldest x₁ l₁) = resp (oldest x₂ l₂))
    (P : List (Op b)) (A B : Op b) (Q : List (Op b))
    (h₁ : incs resp x₁ l₁ = appL P (B :: A :: Q)) (h₂ : incs resp x₂ l₂ = appL P (A :: B :: Q))
    (u w : LV b) :
    sigmaC resp x₁ l₁ u w = sigmaC resp x₂ l₂ u w + (comm B A u w + comm B A u w) := by
  rw [sigmaC_increments, sigmaC_increments, h₁, h₂, omega_exchange, hx, h0, add_assoc]

/-- Reversal with accumulator (`revA l acc = reverse(l) ++ acc`). -/
def revA {α : Type} : List α → List α → List α
  | [], acc => acc
  | a :: l, acc => revA l (a :: acc)

/-- `Σ_C` of an arbitrary stage list (latest first); `0` for the empty list. -/
def sigmaL {α : Type} (resp : α → Op b) : List α → Op b
  | [] => opZero
  | x :: l => sigmaC resp x l

theorem sigmaL_revA {α : Type} (resp : α → Op b) : (s : List α) → (a : α) → (acc : List α) →
    (u w : LV b) → sigmaL resp (revA s (a :: acc)) u w = sigmaL resp (a :: acc) u w + -sigmaL resp (a :: s) u w
  | [], a, acc, u, w => by
    show sigmaL resp (a :: acc) u w = sigmaL resp (a :: acc) u w + -(𝟘 : QStar)
    rw [neg_zero, add_zero]
  | y :: s, a, acc, u, w => by
    show sigmaL resp (revA s (y :: a :: acc)) u w = _
    rw [sigmaL_revA resp s y (a :: acc) u w]
    show comm (resp y) (resp a) u w + sigmaC resp a acc u w + -sigmaC resp y s u w =
      sigmaC resp a acc u w + -(comm (resp a) (resp y) u w + sigmaC resp y s u w)
    rw [comm_antisymm (resp y) (resp a), neg_add, neg_neg, add_comm (comm (resp y) (resp a) u w), add_assoc]

/-- **Order reversal** of a complete history.  The history `K_0 → ⋯ → K_m`, stored as `x :: l`,
traversed backwards is `K_m → ⋯ → K_0`, stored latest first as `revA l [x]`
(`= K_0 :: K_1 :: ⋯ :: K_m`).  Then `Σ_C(reverse H) = −Σ_C(H)`. -/
theorem sigmaL_reverse {α : Type} (resp : α → Op b) (x : α) (l : List α) (u w : LV b) :
    sigmaL resp (revA l [x]) u w = -sigmaC resp x l u w := by
  rw [sigmaL_revA]
  exact zero_add _

theorem revA_appL {α : Type} : (l acc : List α) → revA l acc = appL (revA l []) acc
  | [], _ => rfl
  | a :: l, acc => by
    show revA l (a :: acc) = appL (revA l [a]) acc
    rw [revA_appL l (a :: acc), revA_appL l [a], appL_assoc]
    rfl

theorem opSumL_revA_neg : (ds : List (Op b)) → (u w : LV b) →
    opSumL (revA (mapL opNeg ds) []) u w = -opSumL ds u w
  | [], _, _ => neg_zero.symm
  | D :: ds, u, w => by
    show opSumL (revA (mapL opNeg ds) [opNeg D]) u w = _
    rw [revA_appL, opSumL_appL, opSumL_revA_neg ds u w]
    show -opSumL ds u w + (-D u w + 𝟘) = -(D u w + opSumL ds u w)
    rw [add_zero, neg_add, add_comm]

/-- **Order reversal of the increment path**: the reversed path has increments
`−D_{m-1}, …, −D_0` in reversed chronological order, and `Ω(reverse) = −Ω`. -/
theorem omega_reverse : (ds : List (Op b)) → (u w : LV b) →
    omegaH (revA (mapL opNeg ds) []) u w = -omegaH ds u w
  | [], _, _ => neg_zero.symm
  | D :: ds, u, w => by
    show omegaH (revA (mapL opNeg ds) [opNeg D]) u w = _
    rw [revA_appL, omega_append, omega_reverse ds u w]
    have hs : ∀ u w, opSumL (revA (mapL opNeg ds) []) u w = opNeg (opSumL ds) u w :=
      opSumL_revA_neg ds
    have h1 : ∀ u w, opSumL [opNeg D] u w = opNeg D u w := fun u w => add_zero _
    rw [comm_congr' hs h1 u w, comm_neg_neg, comm_antisymm]
    show -omegaH ds u w + (comm (opNeg D) opZero u w + 𝟘) + -comm D (opSumL ds) u w =
      -(comm D (opSumL ds) u w + omegaH ds u w)
    rw [comm_zero_right (X := opNeg D) (Y := opZero) (fun _ _ => rfl) u w, add_zero, add_zero, neg_add,
      add_comm]

/-! ## Pairwise commuting increments -/

/-- All increments commute pairwise. -/
def PairComm : List (Op b) → Prop
  | [] => True
  | D :: ds => (∀ E, InL E ds → IsZeroOp (comm D E)) ∧ PairComm ds

theorem comm_opSumL_zero (D : Op b) : (ds : List (Op b)) → (∀ E, InL E ds → IsZeroOp (comm D E)) →
    IsZeroOp (comm D (opSumL ds))
  | [], _ => comm_zero_right (fun _ _ => rfl)
  | E :: ds, h => fun u w => by
    show comm D (opAdd E (opSumL ds)) u w = 𝟘
    rw [comm_add_right, h E (Or.inl rfl) u w, comm_opSumL_zero D ds (fun F hF => h F (Or.inr hF)) u w,
      add_zero]

/-- Pairwise commuting increments have vanishing second-order observable. -/
theorem omega_pairComm : (ds : List (Op b)) → PairComm ds → IsZeroOp (omegaH ds)
  | [], _ => fun _ _ => rfl
  | D :: ds, ⟨h, hds⟩ => fun u w => by
    show comm D (opSumL ds) u w + omegaH ds u w = 𝟘
    rw [comm_opSumL_zero D ds h u w, omega_pairComm ds hds u w, add_zero]

/-- **Pairwise commutation criterion**: if all increments commute pairwise, then
`Σ_C(H) = [K_m, K_0]`. -/
theorem sigmaC_pairComm {α : Type} (resp : α → Op b) (x : α) (l : List α)
    (h : PairComm (incs resp x l)) (u w : LV b) :
    sigmaC resp x l u w = comm (resp x) (resp (oldest x l)) u w := by
  rw [sigmaC_increments, omega_pairComm _ h u w, add_zero]

/-- In particular, with `K_0 = 0` and pairwise commuting increments, `Σ_C(H) = 0`. -/
theorem sigmaC_pairComm_zero {α : Type} (resp : α → Op b) (x : α) (l : List α)
    (h : PairComm (incs resp x l)) (h0 : IsZeroOp (resp (oldest x l))) : IsZeroOp (sigmaC resp x l) :=
  fun u w => by rw [sigmaC_zero_initial resp x l h0, omega_pairComm _ h u w]

end LocalStar
end
