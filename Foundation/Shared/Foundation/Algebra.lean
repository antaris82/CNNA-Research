module

public import DimensionFoundation.FiniteSums
public import TreeAnalysis.RationalOrder

@[expose] public section

/-!
# Algebraic and finite-sum helpers over the intrinsic ordered field

Small derived facts used by all Local-Star modules.  Everything is proved from the Foundation
interfaces `CSR`, `CRing`, `TField`, `TOField` and the finite sums `FinSum.sumC`; the only
concrete number carrier used later is the Foundation's `QStar`.

* squares are nonnegative, a square vanishes only at zero;
* finite sums of nonnegative terms, their vanishing and positivity;
* decidability of equality derived from the decidable order of a `TOField`;
* Boolean indicators `ind`, the intrinsic `TreeN`-valued count `cnt` of a Boolean selection of
  children, and the Boolean existence test `anyC`.
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

section Ring

variable {K : Type} [CRing K]

theorem sub_eq_zero_iff (x y : K) : x + -y = 𝟘 ↔ x = y :=
  ⟨eq_of_add_neg_eq_zero, fun h => by rw [h]; exact add_neg_cancel y⟩

theorem sub_zero' (x : K) : x + -𝟘 = x := by
  rw [neg_zero, add_zero]

theorem zero_sub' (x : K) : 𝟘 + -x = -x := zero_add (-x)

theorem neg_sub_eq (x y : K) : -(x + -y) = y + -x := neg_sub' y x

theorem sub_add_cancel' (x y : K) : x + -y + y = x := by
  rw [add_assoc, neg_add_cancel, add_zero]

theorem add_sub_assoc' (x y z : K) : x + y + -z = x + (y + -z) := add_assoc x y (-z)

theorem sub_sub' (x y z : K) : x + -y + -z = x + -(y + z) := by
  rw [neg_add, add_assoc]

theorem sub_add_sub_comm (a b c d : K) : a + -b + (c + -d) = a + c + -(b + d) := by
  rw [add_add_add_comm, neg_add]

theorem eq_of_sub_eq_sub {a b c : K} (h : a + -c = b + -c) : a = b := add_right_cancel h

theorem two_mul' (x : K) : (𝟙 + 𝟙) * x = x + x := by
  rw [right_distrib, one_mul]

/-- The square of a sum. -/
theorem add_mul_self (x y : K) :
    (x + y) * (x + y) = x * x + (𝟙 + 𝟙) * (x * y) + y * y := by
  rw [right_distrib, left_distrib, left_distrib, two_mul', mul_comm y x, add_assoc, add_assoc,
    add_assoc]

theorem neg_mul_neg' (a b : K) : -a * -b = a * b := neg_mul_neg a b

theorem mul_sub_mul_comm (a b : K) : a * b + -(b * a) = 𝟘 := by
  rw [mul_comm b a, add_neg_cancel]

end Ring

section Field

variable {K : Type} [TOField K] {b' : TreeN}

/-- Equality is decidable, from the supplied decidable order. -/
def decEqK (x y : K) : Decidable (x = y) :=
  match decLE x y, decLE y x with
  | isTrue h1, isTrue h2 => isTrue (TOField.le_antisymm h1 h2)
  | isFalse h, _ => isFalse (fun e => h (TOField.le_of_eq e))
  | _, isFalse h => isFalse (fun e => h (TOField.le_of_eq e.symm))

theorem mul_self_nonneg (x : K) : 𝟘 ≤ x * x := by
  cases nonneg_total x with
  | inl h => exact zero_le_of_nonneg (nonneg_mul _ _ h h)
  | inr h =>
    rw [← neg_mul_neg]
    exact zero_le_of_nonneg (nonneg_mul _ _ h h)

theorem eq_zero_of_mul_self_eq_zero {x : K} (h : x * x = 𝟘) : x = 𝟘 :=
  match decEqK x 𝟘 with
  | isTrue e => e
  | isFalse ne => absurd h (mul_ne_zero' ne ne)

theorem mul_self_pos {x : K} (h : x ≠ 𝟘) : 𝟘 < x * x :=
  lt_of_le_of_ne (mul_self_nonneg x) (fun e => mul_ne_zero' h h e.symm)

theorem eq_zero_of_add_eq_zero_nonneg {a c : K} (ha : 𝟘 ≤ a) (hc : 𝟘 ≤ c) (h : a + c = 𝟘) :
    a = 𝟘 := by
  apply TOField.le_antisymm _ ha
  have h2 := add_le_add_left a hc
  rw [add_zero, h] at h2
  exact h2

theorem eq_zero_of_add_eq_zero_nonneg' {a c : K} (ha : 𝟘 ≤ a) (hc : 𝟘 ≤ c) (h : a + c = 𝟘) :
    c = 𝟘 := by
  rw [add_comm] at h
  exact eq_zero_of_add_eq_zero_nonneg hc ha h

theorem ne_zero_of_pos {x : K} (h : 𝟘 < x) : x ≠ 𝟘 := fun e => ne_of_lt h e.symm

theorem one_ne_zero' : (𝟙 : K) ≠ 𝟘 := fun e => zero_ne_one e.symm

/-- `2 ≠ 0` in a field of characteristic zero. -/
theorem two_ne_zero' : (𝟙 + 𝟙 : K) ≠ 𝟘 := by
  have h := natCast_succ_ne_zero (K := K) TreeN.one
  have e : natCast (K := K) (TreeN.succ TreeN.one) = 𝟙 + 𝟙 := by
    show 𝟙 + (𝟙 + 𝟘) = 𝟙 + 𝟙
    rw [add_zero]
  rw [e] at h
  exact h

theorem inv_mul_self {x : K} (h : x ≠ 𝟘) : inv x * x = 𝟙 := inv_mul_cancel' h

theorem mul_inv_self {x : K} (h : x ≠ 𝟘) : x * inv x = 𝟙 := mul_inv_cancel' h

/-- Solving `k * u = s` for `u` when `k ≠ 0`. -/
theorem eq_inv_mul_of_mul_eq {k u s : K} (hk : k ≠ 𝟘) (h : k * u = s) : u = inv k * s := by
  rw [← h, ← mul_assoc, inv_mul_self hk, one_mul]

theorem inv_mul_mul_self {k x : K} (hk : k ≠ 𝟘) : inv k * (k * x) = x := by
  rw [← mul_assoc, inv_mul_self hk, one_mul]

/-! ## Finite sums of nonnegative terms -/

theorem sumC_nonneg : (b : TreeN) → (f : Child b → K) → (∀ i, 𝟘 ≤ f i) → 𝟘 ≤ sumC b f
  | [], _, _ => TOField.le_refl _
  | c :: b, f, h => by
    rw [sumC_cons]
    have h2 := add_le_add (sumC_nonneg b (fun i => f (Child.incl c i)) (fun i => h _))
      (h (Child.last c b))
    rw [add_zero] at h2
    exact h2

theorem sumC_eq_zero_nonneg : (b : TreeN) → (f : Child b → K) → (∀ i, 𝟘 ≤ f i) →
    sumC b f = 𝟘 → ∀ i, f i = 𝟘
  | [], _, _, _, i => (Child.zero_empty i).elim
  | c :: b, f, h, hs, i => by
    rw [sumC_cons] at hs
    have hn := sumC_nonneg b (fun i => f (Child.incl c i)) (fun i => h _)
    have h1 := eq_zero_of_add_eq_zero_nonneg hn (h _) hs
    have h2 := eq_zero_of_add_eq_zero_nonneg' hn (h _) hs
    match Child.decomp c i with
    | Child.Decomp.old y e =>
      rw [e]
      exact sumC_eq_zero_nonneg b (fun i => f (Child.incl c i)) (fun i => h _) h1 y
    | Child.Decomp.new e =>
      rw [e]
      exact h2

theorem sumC_le : (b : TreeN) → {f g : Child b → K} → (∀ i, f i ≤ g i) → sumC b f ≤ sumC b g
  | [], _, _, _ => TOField.le_refl _
  | c :: b, f, g, h => by
    rw [sumC_cons, sumC_cons]
    exact add_le_add (sumC_le b (f := fun i => f (Child.incl c i)) (g := fun i => g (Child.incl c i))
      (fun i => h _)) (h (Child.last c b))

theorem sumC_pos {b : TreeN} {f : Child b → K} (h : ∀ i, 𝟘 ≤ f i) (j : Child b)
    (hj : f j ≠ 𝟘) : 𝟘 < sumC b f :=
  lt_of_le_of_ne (sumC_nonneg b f h) (fun e => hj (sumC_eq_zero_nonneg b f h e.symm j))

/-! ## Linear identities for finite sums -/

theorem sumC_sub (b : TreeN) (f g : Child b → K) :
    sumC b (fun i => f i + -g i) = sumC b f + -sumC b g := by
  have e := sumC_add b f (fun i => -g i)
  rw [sumC_neg] at e
  exact e

theorem sumC_mul_right (b : TreeN) (a : K) (f : Child b → K) :
    sumC b (fun i => f i * a) = sumC b f * a := by
  rw [mul_comm, ← sumC_mul_left]
  exact sumC_congr fun i => mul_comm (f i) a

theorem sumC_eq_zero {b : TreeN} {f : Child b → K} (h : ∀ i, f i = 𝟘) : sumC b f = 𝟘 := by
  rw [sumC_congr h]
  exact sumC_zero b

theorem sumC_const (b : TreeN) (a : K) : sumC b (fun _ => a) = natCast b * a := by
  rw [← sumC_one, ← sumC_mul_right]
  exact sumC_congr fun _ => (one_mul a).symm

/-! ## Boolean indicators -/

/-- The indicator value of a Boolean: `𝟙` for `true`, `𝟘` for `false`. -/
def ind (p : Bool) : K :=
  match p with
  | true => 𝟙
  | false => 𝟘

theorem ind_true : ind (K := K) true = 𝟙 := rfl
theorem ind_false : ind (K := K) false = 𝟘 := rfl

theorem ind_mul_self (p : Bool) : ind (K := K) p * ind p = ind p := by
  cases p
  · exact zero_mul _
  · exact one_mul _

theorem ind_nonneg (p : Bool) : 𝟘 ≤ ind (K := K) p := by
  cases p
  · exact TOField.le_refl _
  · exact zero_le_one

theorem ind_and (p q : Bool) : ind (K := K) (p && q) = ind p * ind q := by
  cases p
  · exact (zero_mul _).symm
  · exact (one_mul _).symm

/-! ## Sifting with Kronecker deltas -/

theorem delta_comm (i j : Child b') : delta (K := K) j 𝟙 i = delta i 𝟙 j :=
  delta_symm (fun _ => 𝟙) j i

theorem sumC_delta_mul (i : Child b') (x : Child b' → K) :
    sumC b' (fun j => delta i 𝟙 j * x j) = x i := by
  rw [sumC_congr (g := fun j => delta i (x i) j) (fun j => by rw [mul_comm]; exact mul_delta x i j)]
  exact sumC_delta b' i (x i)

theorem sumC_mul_delta (i : Child b') (x : Child b' → K) :
    sumC b' (fun j => x j * delta i 𝟙 j) = x i := by
  rw [sumC_congr (g := fun j => delta i (x i) j) (fun j => mul_delta x i j)]
  exact sumC_delta b' i (x i)

theorem sumC_delta_mul' (i : Child b') (x : Child b' → K) :
    sumC b' (fun j => delta j 𝟙 i * x j) = x i := by
  rw [sumC_congr (g := fun j => delta i 𝟙 j * x j) (fun j => by rw [delta_comm])]
  exact sumC_delta_mul i x

theorem sumC_mul_delta' (i : Child b') (x : Child b' → K) :
    sumC b' (fun j => x j * delta j 𝟙 i) = x i := by
  rw [sumC_congr (g := fun j => x j * delta i 𝟙 j) (fun j => by rw [delta_comm])]
  exact sumC_mul_delta i x

end Field

/-! ## Counting and existence over the finite alphabet -/

/-- The number of selected children, as an intrinsic path count. -/
def cnt : (b : TreeN) → (Child b → Bool) → TreeN
  | [], _ => TreeN.zero
  | c :: b, A => cnt b (fun i => A (Child.incl c i)) +
      (match A (Child.last c b) with
       | true => TreeN.one
       | false => TreeN.zero)

/-- Boolean test: some child is selected. -/
def anyC : (b : TreeN) → (Child b → Bool) → Bool
  | [], _ => false
  | c :: b, A => anyC b (fun i => A (Child.incl c i)) || A (Child.last c b)

theorem anyC_true_iff : (b : TreeN) → (A : Child b → Bool) → (anyC b A = true ↔ ∃ i, A i = true)
  | [], _ => ⟨fun h => (nomatch h), fun ⟨i, _⟩ => (Child.zero_empty i).elim⟩
  | c :: b, A => by
    have ih := anyC_true_iff b (fun i => A (Child.incl c i))
    show (anyC b (fun i => A (Child.incl c i)) || A (Child.last c b)) = true ↔ _
    constructor
    · intro h
      cases h1 : anyC b (fun i => A (Child.incl c i)) with
      | true =>
        obtain ⟨i, hi⟩ := ih.mp h1
        exact ⟨Child.incl c i, hi⟩
      | false =>
        rw [h1] at h
        exact ⟨Child.last c b, h⟩
    · intro ⟨i, hi⟩
      match Child.decomp c i with
      | Child.Decomp.old y e =>
        rw [e] at hi
        rw [ih.mpr ⟨y, hi⟩]
        rfl
      | Child.Decomp.new e =>
        rw [e] at hi
        rw [hi]
        cases anyC b (fun i => A (Child.incl c i)) <;> rfl

theorem anyC_false_iff (b : TreeN) (A : Child b → Bool) :
    anyC b A = false ↔ ∀ i, A i = false := by
  constructor
  · intro h i
    cases hi : A i with
    | false => rfl
    | true =>
      have h2 := (anyC_true_iff b A).mpr ⟨i, hi⟩
      rw [h] at h2
      exact nomatch h2
  · intro h
    cases h2 : anyC b A with
    | false => rfl
    | true =>
      obtain ⟨i, hi⟩ := (anyC_true_iff b A).mp h2
      rw [h i] at hi
      exact nomatch hi

section Count

variable {K : Type} [TOField K]

/-- The finite sum of indicators is the image of the intrinsic count. -/
theorem sumC_ind : (b : TreeN) → (A : Child b → Bool) →
    sumC b (fun i => ind (K := K) (A i)) = natCast (cnt b A)
  | [], _ => rfl
  | c :: b, A => by
    rw [sumC_cons, sumC_ind b (fun i => A (Child.incl c i))]
    show _ = natCast (cnt b (fun i => A (Child.incl c i)) + _)
    rw [natCast_add]
    cases A (Child.last c b)
    · rfl
    · show _ + 𝟙 = _ + natCast TreeN.one
      rw [natCast_one]

theorem cnt_eq_zero_iff (b : TreeN) (A : Child b → Bool) :
    cnt b A = TreeN.zero ↔ ∀ i, A i = false := by
  constructor
  · intro h i
    cases hi : A i with
    | false => rfl
    | true =>
      have hs := sumC_ind (K := QStar) b A
      rw [h] at hs
      have h0 := sumC_eq_zero_nonneg b (fun i => ind (K := QStar) (A i))
        (fun i => ind_nonneg _) hs i
      rw [hi] at h0
      exact absurd h0 one_ne_zero'
  · intro h
    have hs := sumC_ind (K := QStar) b A
    have e : sumC b (fun i => ind (K := QStar) (A i)) = 𝟘 := by
      rw [sumC_congr (g := fun _ => (𝟘 : QStar)) (fun i => by rw [h i]; rfl)]
      exact sumC_zero b
    rw [e] at hs
    exact natCast_injective (K := QStar) hs.symm

/-- The cardinality of a selection, in the field. -/
def card (b : TreeN) (A : Child b → Bool) : K := natCast (cnt b A)

theorem card_eq_sum (b : TreeN) (A : Child b → Bool) :
    card (K := K) b A = sumC b (fun i => ind (A i)) := (sumC_ind b A).symm

theorem card_ne_zero {b : TreeN} {A : Child b → Bool} {i : Child b} (hi : A i = true) :
    card (K := K) b A ≠ 𝟘 := by
  rw [card_eq_sum]
  apply ne_zero_of_pos
  apply sumC_pos (fun i => ind_nonneg _) i
  rw [hi]
  exact one_ne_zero'

theorem card_pos {b : TreeN} {A : Child b → Bool} {i : Child b} (hi : A i = true) :
    𝟘 < card (K := K) b A := by
  rw [card_eq_sum]
  apply sumC_pos (fun i => ind_nonneg _) i
  rw [hi]
  exact one_ne_zero'

end Count

/-! ## Intrinsic list count (moved from `Classification`, Task 13 import repair) -/

/-- Number of entries of a list, as an intrinsic count. -/
def countL {α : Type} : List α → TreeN
  | [] => TreeN.zero
  | _ :: l => TreeN.succ (countL l)


end LocalStar
end
