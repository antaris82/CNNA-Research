module

public import Foundation.ListSums
public import TreeAnalysis.RealOrderApartness

@[expose] public section

open CSR CRing TField TOField FinSum ListOps TreeR

namespace LocalStar
namespace SComplex

/-- Finite list sums with values in `TreeR QStar`. -/
def sumRL {α : Type} : List α → (α → TreeR QStar) → TreeR QStar
  | [], _ => 𝟘
  | x :: l, f => f x + sumRL l f

theorem sumRL_congr {α : Type} {f g : α → TreeR QStar} : (l : List α) → (∀ x, InL x l → f x = g x) →
    sumRL l f = sumRL l g
  | [], _ => rfl
  | x :: l, h => by
    show f x + sumRL l f = g x + sumRL l g
    rw [h x (Or.inl rfl), sumRL_congr l (fun y hy => h y (Or.inr hy))]

/-- Rational finite sums embed into real finite sums. -/
theorem sumRL_ofQ {α : Type} (f : α → QStar) : (l : List α) →
    sumRL l (fun x => TreeR.ofQ (f x)) = TreeR.ofQ (sumL l f)
  | [] => rfl
  | x :: l => by
    show TreeR.ofQ (f x) + sumRL l (fun x => TreeR.ofQ (f x)) = TreeR.ofQ (f x + sumL l f)
    rw [sumRL_ofQ f l, TreeR.ofQ_add]

section RealSums

variable {α β : Type}

theorem sumRL_nil (f : α → TreeR QStar) : sumRL [] f = 𝟘 := rfl

theorem sumRL_cons (a : α) (l : List α) (f : α → TreeR QStar) : sumRL (a :: l) f = f a + sumRL l f :=
  rfl

theorem sumRL_add (f g : α → TreeR QStar) : (l : List α) →
    sumRL l (fun x => f x + g x) = sumRL l f + sumRL l g
  | [] => (add_zero _).symm
  | x :: l => by
    show f x + g x + sumRL l (fun x => f x + g x) = f x + sumRL l f + (g x + sumRL l g)
    rw [sumRL_add f g l, add_add_add_comm]

theorem sumRL_neg (f : α → TreeR QStar) : (l : List α) → sumRL l (fun x => -f x) = -sumRL l f
  | [] => neg_zero.symm
  | x :: l => by
    show -f x + sumRL l (fun x => -f x) = -(f x + sumRL l f)
    rw [sumRL_neg f l, neg_add]

theorem sumRL_mul_left (c : TreeR QStar) (f : α → TreeR QStar) : (l : List α) →
    sumRL l (fun x => c * f x) = c * sumRL l f
  | [] => (mul_zero c).symm
  | x :: l => by
    show c * f x + sumRL l (fun x => c * f x) = c * (f x + sumRL l f)
    rw [sumRL_mul_left c f l, left_distrib]

theorem sumRL_appL (f : α → TreeR QStar) : (l m : List α) →
    sumRL (appL l m) f = sumRL l f + sumRL m f
  | [], _ => (zero_add _).symm
  | x :: l, m => by
    show f x + sumRL (appL l m) f = f x + sumRL l f + sumRL m f
    rw [sumRL_appL f l m, add_assoc]

theorem sumRL_bindL (g : α → List β) (f : β → TreeR QStar) : (l : List α) →
    sumRL (bindL g l) f = sumRL l (fun a => sumRL (g a) f)
  | [] => rfl
  | x :: l => by
    show sumRL (appL (g x) (bindL g l)) f = sumRL (g x) f + sumRL l (fun a => sumRL (g a) f)
    rw [sumRL_appL, sumRL_bindL g f l]

theorem sumRL_eq_zero {f : α → TreeR QStar} : (l : List α) → (∀ x, InL x l → f x = 𝟘) →
    sumRL l f = 𝟘
  | [], _ => rfl
  | x :: l, h => by
    show f x + sumRL l f = 𝟘
    rw [h x (Or.inl rfl), sumRL_eq_zero l (fun y hy => h y (Or.inr hy)), add_zero]

theorem sumRL_le {f g : α → TreeR QStar} : (l : List α) → (∀ x, InL x l → f x ≤ g x) →
    sumRL l f ≤ sumRL l g
  | [], _ => TreeR.le_refl _
  | x :: l, h => TreeR.add_le_add (h x (Or.inl rfl)) (sumRL_le l (fun y hy => h y (Or.inr hy)))

theorem sumRL_nonneg {f : α → TreeR QStar} (l : List α) (h : ∀ x, InL x l → 𝟘 ≤ f x) :
    𝟘 ≤ sumRL l f := by
  have h1 := sumRL_le (f := fun _ => (𝟘 : TreeR QStar)) l h
  rw [sumRL_eq_zero l (fun _ _ => rfl)] at h1
  exact h1

theorem sumRL_swap (f : α → β → TreeR QStar) (m : List β) : (l : List α) →
    sumRL l (fun x => sumRL m (fun y => f x y)) = sumRL m (fun y => sumRL l (fun x => f x y))
  | [] => (sumRL_eq_zero m (fun _ _ => rfl)).symm
  | x :: l => by
    show sumRL m (fun y => f x y) + sumRL l (fun x => sumRL m (fun y => f x y)) =
      sumRL m (fun y => f x y + sumRL l (fun x => f x y))
    rw [sumRL_add, sumRL_swap f m l]

/-- A real sum of a single term. -/
theorem sumRL_single (a : α) (f : α → TreeR QStar) : sumRL [a] f = f a := add_zero _

variable [DecidableEq α]

/-- Real sifting with a rational point indicator over a duplicate-free list. -/
theorem sumRL_pt {l : List α} (hl : NodupL l) (a : α) (g : α → TreeR QStar) :
    sumRL l (fun x => TreeR.ofQ (pt a x) * g x) = TreeR.ofQ (ind (memB a l)) * g a := by
  induction l with
  | nil =>
    show 𝟘 = TreeR.ofQ (ind false) * g a
    rw [ind_false, TreeR.ofQ_zero, zero_mul]
  | cons y l ih =>
    show TreeR.ofQ (pt a y) * g y + sumRL l (fun x => TreeR.ofQ (pt a x) * g x) =
      TreeR.ofQ (ind (decide (a = y) || memB a l)) * g a
    rw [ih hl.2]
    match decEq y a with
    | isTrue e =>
      rw [e, pt_self, TreeR.ofQ_one, one_mul, decide_eq_true rfl,
        memB_false (fun h => hl.1 (e ▸ h)), ind_false, TreeR.ofQ_zero, zero_mul, add_zero]
      show g a = TreeR.ofQ (ind true) * g a
      rw [ind_true, TreeR.ofQ_one, one_mul]
    | isFalse ne =>
      rw [pt_ne ne, TreeR.ofQ_zero, zero_mul, zero_add, decide_eq_false (fun e => ne e.symm)]
      rfl

theorem sumRL_pt_mem {l : List α} (hl : NodupL l) {a : α} (ha : InL a l) (g : α → TreeR QStar) :
    sumRL l (fun x => TreeR.ofQ (pt a x) * g x) = g a := by
  rw [sumRL_pt hl, memB_true ha, ind_true, TreeR.ofQ_one, one_mul]

/-- **Change of carrier** for real sums (the real counterpart of `sumL_sub_carrier`). -/
theorem sumRL_sub_carrier {l m : List α} (hl : NodupL l) (hm : NodupL m)
    (hsub : ∀ x, InL x l → InL x m) {f : α → TreeR QStar}
    (hz : ∀ x, InL x m → ¬ InL x l → f x = 𝟘) : sumRL l f = sumRL m f := by
  have e1 : sumRL l f = sumRL l (fun x => sumRL m (fun y => TreeR.ofQ (pt x y) * f y)) :=
    sumRL_congr _ fun x hx => (sumRL_pt_mem hm (hsub x hx) f).symm
  rw [e1, sumRL_swap]
  refine sumRL_congr _ fun y hy => ?_
  rw [sumRL_congr (g := fun x => TreeR.ofQ (pt y x) * f y) _ (fun x _ => by rw [pt_comm]),
    sumRL_pt hl]
  cases e : memB y l with
  | true => rw [ind_true, TreeR.ofQ_one, one_mul]
  | false => rw [ind_false, TreeR.ofQ_zero, zero_mul, hz y hy ((memB_false_iff y l).mp e)]

/-- **Enumeration invariance** of real sums. -/
theorem sumRL_perm {l m : List α} (hl : NodupL l) (hm : NodupL m) (h : ∀ x, InL x l ↔ InL x m)
    (f : α → TreeR QStar) : sumRL l f = sumRL m f :=
  sumRL_sub_carrier hl hm (fun x hx => (h x).mp hx) (fun x hx hn => absurd ((h x).mpr hx) hn)

/-- **Carrier comparison for nonnegative terms**: a sum over a duplicate-free list `l` is at most the
sum over a duplicate-free `m` of a function that is nonnegative on `m` and vanishes on `l \ m`. -/
theorem sumRL_le_carrier {l m : List α} (hl : NodupL l) (hm : NodupL m) {f : α → TreeR QStar}
    (hz : ∀ x, InL x l → ¬ InL x m → f x = 𝟘) (hf : ∀ x, InL x m → 𝟘 ≤ f x) :
    sumRL l f ≤ sumRL m f := by
  have e1 : sumRL l f = sumRL l (fun x => sumRL m (fun y => TreeR.ofQ (pt x y) * f y)) :=
    sumRL_congr _ fun x hx => by
      rw [sumRL_pt hm]
      cases e : memB x m with
      | true => rw [ind_true, TreeR.ofQ_one, one_mul]
      | false => rw [ind_false, TreeR.ofQ_zero, zero_mul, hz x hx ((memB_false_iff x m).mp e)]
  rw [e1, sumRL_swap]
  refine sumRL_le _ fun y hy => ?_
  rw [sumRL_congr (g := fun x => TreeR.ofQ (pt y x) * f y) _ (fun x _ => by rw [pt_comm]),
    sumRL_pt hl]
  cases memB y l with
  | true => rw [ind_true, TreeR.ofQ_one, one_mul]; exact TreeR.le_refl _
  | false => rw [ind_false, TreeR.ofQ_zero, zero_mul]; exact hf y hy

theorem sumRL_le_carrier_diff_nonneg {l m : List α} (hl : NodupL l) (hm : NodupL m) {f : α → TreeR QStar}
    (hz : ∀ x, InL x l → ¬ InL x m → f x = 𝟘) (hf : ∀ x, InL x m → ¬ InL x l → 𝟘 ≤ f x) :
    sumRL l f ≤ sumRL m f := by
  have e1 : sumRL l f = sumRL l (fun x => sumRL m (fun y => TreeR.ofQ (pt x y) * f y)) :=
    sumRL_congr _ fun x hx => by
      rw [sumRL_pt hm]
      cases e : memB x m with
      | true => rw [ind_true, TreeR.ofQ_one, one_mul]
      | false => rw [ind_false, TreeR.ofQ_zero, zero_mul, hz x hx ((memB_false_iff x m).mp e)]
  rw [e1, sumRL_swap]
  refine sumRL_le _ fun y hy => ?_
  rw [sumRL_congr (g := fun x => TreeR.ofQ (pt y x) * f y) _ (fun x _ => by rw [pt_comm]),
    sumRL_pt hl]
  cases e : memB y l with
  | true => rw [ind_true, TreeR.ofQ_one, one_mul]; exact TreeR.le_refl _
  | false =>
    rw [ind_false, TreeR.ofQ_zero, zero_mul]
    exact hf y hy ((memB_false_iff y l).mp e)

theorem sumRL_le_of_subset {l m : List α} (hl : NodupL l) (hm : NodupL m)
    (hsub : ∀ x, InL x l → InL x m) {f : α → TreeR QStar} (hf : ∀ x, InL x m → 𝟘 ≤ f x) :
    sumRL l f ≤ sumRL m f :=
  sumRL_le_carrier hl hm (fun x hx hn => absurd (hsub x hx) hn) hf

end RealSums

end SComplex
end LocalStar
end
