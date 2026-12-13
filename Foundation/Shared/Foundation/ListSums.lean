module

public import Foundation.Algebra
public import PrimitiveTree.FiniteWords

@[expose] public section

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

/-! ## Finite sums over enumerated lists -/

section Sums

variable {α : Type}

/-- The finite sum of `f` over the listed elements. -/
def sumL : List α → (α → QStar) → QStar
  | [], _ => 𝟘
  | a :: l, f => f a + sumL l f

theorem sumL_nil (f : α → QStar) : sumL [] f = 𝟘 := rfl

theorem sumL_cons (a : α) (l : List α) (f : α → QStar) : sumL (a :: l) f = f a + sumL l f := rfl

/-- `sumL` is the Foundation's list sum of the mapped list. -/
theorem sumL_eq_sumList (l : List α) (f : α → QStar) : sumL l f = sumList (mapL f l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + sumL l f = f a + sumList (mapL f l)
    rw [ih]

theorem sumL_congr {l : List α} {f g : α → QStar} (h : ∀ x, InL x l → f x = g x) :
    sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show f a + sumL l f = g a + sumL l g
    rw [h a (Or.inl rfl), ih (fun x hx => h x (Or.inr hx))]

theorem sumL_add (l : List α) (f g : α → QStar) :
    sumL l (fun x => f x + g x) = sumL l f + sumL l g := by
  induction l with
  | nil => exact (add_zero 𝟘).symm
  | cons a l ih =>
    show f a + g a + sumL l (fun x => f x + g x) = f a + sumL l f + (g a + sumL l g)
    rw [ih, add_add_add_comm]

theorem sumL_neg (l : List α) (f : α → QStar) : sumL l (fun x => -f x) = -sumL l f := by
  induction l with
  | nil => exact neg_zero.symm
  | cons a l ih =>
    show -f a + sumL l (fun x => -f x) = -(f a + sumL l f)
    rw [ih, neg_add]

theorem sumL_sub (l : List α) (f g : α → QStar) :
    sumL l (fun x => f x + -g x) = sumL l f + -sumL l g := by
  rw [sumL_add, sumL_neg]

theorem sumL_mul_left (l : List α) (a : QStar) (f : α → QStar) :
    sumL l (fun x => a * f x) = a * sumL l f := by
  induction l with
  | nil => exact (mul_zero a).symm
  | cons c l ih =>
    show a * f c + sumL l (fun x => a * f x) = a * (f c + sumL l f)
    rw [ih, left_distrib]

theorem sumL_mul_right (l : List α) (a : QStar) (f : α → QStar) :
    sumL l (fun x => f x * a) = sumL l f * a := by
  rw [mul_comm (sumL l f) a, ← sumL_mul_left]
  exact sumL_congr fun x _ => mul_comm (f x) a

theorem sumL_zero (l : List α) : sumL l (fun _ => (𝟘 : QStar)) = 𝟘 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show 𝟘 + sumL l (fun _ => (𝟘 : QStar)) = 𝟘
    rw [ih, add_zero]

theorem sumL_eq_zero {l : List α} {f : α → QStar} (h : ∀ x, InL x l → f x = 𝟘) :
    sumL l f = 𝟘 := by
  rw [sumL_congr h]
  exact sumL_zero l

theorem sumL_appL (l m : List α) (f : α → QStar) : sumL (appL l m) f = sumL l f + sumL m f := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons a l ih =>
    show f a + sumL (appL l m) f = f a + sumL l f + sumL m f
    rw [ih, add_assoc]

/-- Exchange of two finite sums. -/
theorem sumL_swap {β : Type} (l : List α) (m : List β) (g : α → β → QStar) :
    sumL l (fun x => sumL m (fun y => g x y)) = sumL m (fun y => sumL l (fun x => g x y)) := by
  induction l with
  | nil => exact (sumL_zero m).symm
  | cons a l ih =>
    show sumL m (fun y => g a y) + sumL l (fun x => sumL m (fun y => g x y)) =
      sumL m (fun y => g a y + sumL l (fun x => g x y))
    rw [ih, sumL_add]

theorem sumL_nonneg {l : List α} {f : α → QStar} (h : ∀ x, InL x l → 𝟘 ≤ f x) : 𝟘 ≤ sumL l f := by
  induction l with
  | nil => exact TOField.le_refl _
  | cons a l ih =>
    have h2 := add_le_add (h a (Or.inl rfl)) (ih (fun x hx => h x (Or.inr hx)))
    rw [add_zero] at h2
    exact h2

theorem sumL_eq_zero_nonneg {l : List α} {f : α → QStar} (h : ∀ x, InL x l → 𝟘 ≤ f x)
    (hs : sumL l f = 𝟘) : ∀ x, InL x l → f x = 𝟘 := by
  induction l with
  | nil => exact fun _ hx => hx.elim
  | cons a l ih =>
    have hn := sumL_nonneg (fun x hx => h x (Or.inr hx))
    have h1 := eq_zero_of_add_eq_zero_nonneg (h a (Or.inl rfl)) hn hs
    have h2 := eq_zero_of_add_eq_zero_nonneg' (h a (Or.inl rfl)) hn hs
    intro x hx
    cases hx with
    | inl e => rw [e]; exact h1
    | inr hx => exact ih (fun y hy => h y (Or.inr hy)) h2 x hx

theorem sumL_pos {l : List α} {f : α → QStar} (h : ∀ x, InL x l → 𝟘 ≤ f x) {a : α}
    (ha : InL a l) (hne : f a ≠ 𝟘) : 𝟘 < sumL l f :=
  lt_of_le_of_ne (sumL_nonneg h) (fun e => hne (sumL_eq_zero_nonneg h e.symm a ha))

theorem sumL_le {l : List α} {f g : α → QStar} (h : ∀ x, InL x l → f x ≤ g x) :
    sumL l f ≤ sumL l g := by
  induction l with
  | nil => exact TOField.le_refl _
  | cons a l ih => exact add_le_add (h a (Or.inl rfl)) (ih (fun x hx => h x (Or.inr hx)))

/-! ## Boolean membership and point indicators -/

variable [DecidableEq α]

/-- Boolean membership in a list. -/
def memB (a : α) : List α → Bool
  | [] => false
  | x :: l => decide (a = x) || memB a l

theorem memB_iff (a : α) (l : List α) : memB a l = true ↔ InL a l := by
  induction l with
  | nil => exact ⟨fun h => (nomatch h), fun h => (False.elim h)⟩
  | cons x l ih =>
    show (decide (a = x) || memB a l) = true ↔ (a = x ∨ InL a l)
    constructor
    · intro h
      cases hd : decide (a = x) with
      | true => exact Or.inl (of_decide_eq_true hd)
      | false =>
        rw [hd] at h
        exact Or.inr (ih.mp h)
    · intro h
      cases h with
      | inl e => rw [decide_eq_true e]; rfl
      | inr h => rw [ih.mpr h]; cases decide (a = x) <;> rfl

theorem memB_false_iff (a : α) (l : List α) : memB a l = false ↔ ¬ InL a l := by
  constructor
  · intro h h'
    rw [(memB_iff a l).mpr h'] at h
    exact nomatch h
  · intro h
    cases e : memB a l with
    | false => rfl
    | true => exact absurd ((memB_iff a l).mp e) h

theorem memB_true {a : α} {l : List α} (h : InL a l) : memB a l = true := (memB_iff a l).mpr h

theorem memB_false {a : α} {l : List α} (h : ¬ InL a l) : memB a l = false :=
  (memB_false_iff a l).mpr h

/-- Two lists with the same members have the same Boolean membership. -/
theorem memB_congr {l m : List α} (h : ∀ x, InL x l ↔ InL x m) (a : α) : memB a l = memB a m := by
  cases e : memB a m with
  | true => exact memB_true ((h a).mpr ((memB_iff a m).mp e))
  | false => exact memB_false (fun h' => (memB_false_iff a m).mp e ((h a).mp h'))

/-- The point indicator of `a`: `𝟙` at `a`, `𝟘` elsewhere. -/
def pt (a x : α) : QStar := ind (decide (x = a))

theorem pt_self (a : α) : pt a a = 𝟙 := by
  unfold pt
  rw [decide_eq_true rfl]
  rfl

theorem pt_ne {a x : α} (h : x ≠ a) : pt a x = 𝟘 := by
  unfold pt
  rw [decide_eq_false h]
  rfl

theorem pt_comm (a x : α) : pt a x = pt x a := by
  match decEq x a with
  | isTrue h => rw [h]
  | isFalse h => rw [pt_ne h, pt_ne (fun e => h e.symm)]

theorem pt_nonneg (a x : α) : 𝟘 ≤ pt a x := ind_nonneg _

theorem pt_mul_self (a x : α) : pt a x * pt a x = pt a x := ind_mul_self _

/-- Sifting with a point indicator over a duplicate-free list. -/
theorem sumL_pt {l : List α} (hl : NodupL l) (a : α) (g : α → QStar) :
    sumL l (fun x => pt a x * g x) = ind (memB a l) * g a := by
  induction l with
  | nil => exact (zero_mul _).symm
  | cons y l ih =>
    show pt a y * g y + sumL l (fun x => pt a x * g x) = ind (decide (a = y) || memB a l) * g a
    rw [ih hl.2]
    match decEq y a with
    | isTrue e =>
      rw [e, pt_self, one_mul, decide_eq_true rfl, memB_false (fun h => hl.1 (e ▸ h)), ind_false,
        zero_mul, add_zero]
      exact (one_mul _).symm
    | isFalse ne =>
      rw [pt_ne ne, zero_mul, zero_add, decide_eq_false (fun e => ne e.symm)]
      rfl

theorem sumL_pt_mem {l : List α} (hl : NodupL l) {a : α} (ha : InL a l) (g : α → QStar) :
    sumL l (fun x => pt a x * g x) = g a := by
  rw [sumL_pt hl, memB_true ha, ind_true, one_mul]

theorem sumL_pt_not_mem {l : List α} (hl : NodupL l) {a : α} (ha : ¬ InL a l) (g : α → QStar) :
    sumL l (fun x => pt a x * g x) = 𝟘 := by
  rw [sumL_pt hl, memB_false ha, ind_false, zero_mul]

theorem sumL_mul_pt {l : List α} (hl : NodupL l) {a : α} (ha : InL a l) (g : α → QStar) :
    sumL l (fun x => g x * pt a x) = g a := by
  rw [sumL_congr (g := fun x => pt a x * g x) (fun x _ => mul_comm _ _)]
  exact sumL_pt_mem hl ha g

/-- **Change of carrier.** A sum over a duplicate-free `l` equals the sum over any duplicate-free
`m ⊇ l` of a function vanishing on `m \ l`. -/
theorem sumL_sub_carrier {l m : List α} (hl : NodupL l) (hm : NodupL m)
    (hsub : ∀ x, InL x l → InL x m) {f : α → QStar} (hz : ∀ x, InL x m → ¬ InL x l → f x = 𝟘) :
    sumL l f = sumL m f := by
  have e1 : sumL l f = sumL l (fun x => sumL m (fun y => pt x y * f y)) :=
    sumL_congr fun x hx => (sumL_pt_mem hm (hsub x hx) f).symm
  rw [e1, sumL_swap]
  refine sumL_congr fun y hy => ?_
  rw [sumL_congr (g := fun x => pt y x * f y) (fun x _ => by rw [pt_comm]), sumL_pt hl]
  cases e : memB y l with
  | true => exact one_mul _
  | false => rw [ind_false, zero_mul, hz y hy ((memB_false_iff y l).mp e)]

/-- **Enumeration invariance**: duplicate-free lists with the same members give the same sum. -/
theorem sumL_perm {l m : List α} (hl : NodupL l) (hm : NodupL m) (h : ∀ x, InL x l ↔ InL x m)
    (f : α → QStar) : sumL l f = sumL m f :=
  sumL_sub_carrier hl hm (fun x hx => (h x).mp hx) (fun x hx hn => absurd ((h x).mpr hx) hn)

end Sums

/-! ## Structural list helpers -/

section Lists

variable {α β : Type}

/-- Concatenated images, by structural recursion. -/
def bindL (f : α → List β) : List α → List β
  | [] => []
  | a :: l => appL (f a) (bindL f l)

theorem inL_appL_cases {a : α} : (l m : List α) → InL a (appL l m) → InL a l ∨ InL a m
  | [], _, h => Or.inr h
  | _ :: l, m, h =>
    match h with
    | Or.inl e => Or.inl (Or.inl e)
    | Or.inr h =>
      match inL_appL_cases l m h with
      | Or.inl h' => Or.inl (Or.inr h')
      | Or.inr h' => Or.inr h'

theorem nodup_appL_of_disj : (l m : List α) → NodupL l → NodupL m →
    (∀ a, InL a l → InL a m → False) → NodupL (appL l m)
  | [], _, _, hm, _ => hm
  | x :: l, m, hl, hm, hd => by
    refine ⟨fun h => ?_, nodup_appL_of_disj l m hl.2 hm (fun a ha hb => hd a (Or.inr ha) hb)⟩
    cases inL_appL_cases l m h with
    | inl h' => exact hl.1 h'
    | inr h' => exact hd x (Or.inl rfl) h'

theorem inL_bindL_iff (f : α → List β) (l : List α) (e : β) :
    InL e (bindL f l) ↔ ∃ a, InL a l ∧ InL e (f a) := by
  induction l with
  | nil => exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => h.elim⟩
  | cons x l ih =>
    constructor
    · intro h
      cases inL_appL_cases (f x) (bindL f l) h with
      | inl h' => exact ⟨x, Or.inl rfl, h'⟩
      | inr h' =>
        obtain ⟨a, ha, he⟩ := ih.mp h'
        exact ⟨a, Or.inr ha, he⟩
    · intro ⟨a, ha, he⟩
      cases ha with
      | inl e' => rw [e'] at he; exact inL_appL_left _ he
      | inr ha => exact inL_appL_right _ (ih.mpr ⟨a, ha, he⟩)

theorem nodup_bindL (f : α → List β) {l : List α} (hl : NodupL l) (hf : ∀ a, NodupL (f a))
    (hd : ∀ a a' e, InL e (f a) → InL e (f a') → a = a') : NodupL (bindL f l) := by
  induction l with
  | nil => exact trivial
  | cons x l ih =>
    refine nodup_appL_of_disj _ _ (hf x) (ih hl.2) (fun e h1 h2 => ?_)
    obtain ⟨a, ha, he⟩ := (inL_bindL_iff f l e).mp h2
    have hxa := hd x a e h1 he
    rw [hxa] at hl
    exact hl.1 ha

theorem sumL_bindL (f : α → List β) (l : List α) (g : β → QStar) :
    sumL (bindL f l) g = sumL l (fun a => sumL (f a) g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show sumL (appL (f x) (bindL f l)) g = sumL (f x) g + sumL l (fun a => sumL (f a) g)
    rw [sumL_appL, ih]

theorem appL_eq_nil {l m : List α} (h : appL l m = []) : m = [] := by
  cases l with
  | nil => exact h
  | cons a l => exact nomatch h

end Lists

namespace FTree

/-- Duplicate removal (structural recursion, keeps the last occurrence). -/
def dedupL {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l =>
    match memB a l with
    | true => dedupL l
    | false => a :: dedupL l

theorem mem_dedupL {α : Type} [DecidableEq α] : (l : List α) → (x : α) → (InL x (dedupL l) ↔ InL x l)
  | [], _ => Iff.rfl
  | a :: l, x => by
    cases h : memB a l with
    | true =>
      show InL x (match memB a l with | true => dedupL l | false => a :: dedupL l) ↔ _
      rw [h]
      refine ⟨fun hx => Or.inr ((mem_dedupL l x).mp hx), fun hx => ?_⟩
      cases hx with
      | inl e => rw [e]; exact (mem_dedupL l a).mpr ((memB_iff a l).mp h)
      | inr hx => exact (mem_dedupL l x).mpr hx
    | false =>
      show InL x (match memB a l with | true => dedupL l | false => a :: dedupL l) ↔ _
      rw [h]
      exact ⟨fun hx => hx.elim Or.inl (fun hx => Or.inr ((mem_dedupL l x).mp hx)),
        fun hx => hx.elim Or.inl (fun hx => Or.inr ((mem_dedupL l x).mpr hx))⟩

theorem nodup_dedupL {α : Type} [DecidableEq α] : (l : List α) → NodupL (dedupL l)
  | [] => trivial
  | a :: l => by
    cases h : memB a l with
    | true =>
      show NodupL (match memB a l with | true => dedupL l | false => a :: dedupL l)
      rw [h]
      exact nodup_dedupL l
    | false =>
      show NodupL (match memB a l with | true => dedupL l | false => a :: dedupL l)
      rw [h]
      exact ⟨fun hx => (memB_false_iff a l).mp h ((mem_dedupL l a).mp hx), nodup_dedupL l⟩

end FTree

end LocalStar
end
