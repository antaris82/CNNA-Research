import Phase3_0206.GenesisDRPResidualCoupling
import Foundation.Algebra

open CSR CRing TField TOField
namespace LocalStar.Rootless.DiscreteResourceDraft

local notation "o" => TreeN.zero
local notation "one" => TreeN.one
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

def sumCounts : List TreeN → TreeN
  | [] => o
  | n :: ns => n + sumCounts ns

theorem sumCounts_zero_entries (ns : List TreeN) (h : sumCounts ns = o) :
    ∀ n ∈ ns, n = o := by
  induction ns with
  | nil => intro n hn; cases hn
  | cons a ns ih =>
    change a + sumCounts ns = o at h
    intro n hn
    cases hn with
    | head => exact TreeN.eq_zero_of_add_eq_zero_left h
    | tail _ hm => exact ih (TreeN.eq_zero_of_add_eq_zero_right h) n hm

theorem add_eq_one_cases (a b : TreeN) (h : a + b = one) :
    (a = o ∧ b = one) ∨ (a = one ∧ b = o) := by
  cases a with
  | nil => exact Or.inl ⟨rfl,h⟩
  | cons c a =>
    cases c
    have he : a + b = o := TreeN.succ_injective h
    have ha := TreeN.eq_zero_of_add_eq_zero_left he
    exact Or.inr ⟨congrArg TreeN.succ ha,TreeN.eq_zero_of_add_eq_zero_right he⟩

theorem double_ne_one (n : TreeN) : n + n ≠ one := by
  intro h
  cases add_eq_one_cases n n h with
  | inl h => exact TreeN.succ_ne_zero o (h.2.symm.trans h.1)
  | inr h => exact TreeN.succ_ne_zero o (h.1.symm.trans h.2)

theorem no_additive_count_on_ring {A : Type} [CRing A] (C : A → TreeN)
    (hz : C 𝟘 = o) (ha : ∀ x y, C (x+y) = C x + C y) (x : A) : C x = o := by
  have h := (ha x (-x)).symm
  rw [add_neg_cancel,hz] at h
  exact TreeN.eq_zero_of_add_eq_zero_left h

theorem no_unit_additive_positive_budget (C : Q → TreeN)
    (hunit : C 𝟙 = one)
    (ha : ∀ x y : Q, 𝟘 ≤ x → 𝟘 ≤ y → C (x+y) = C x + C y) : False := by
  have hp := TOField.le_of_lt (eps_pos (K := Q) one)
  have he := ha (eps one) (eps one) hp hp
  have hhalf : eps (K := Q) one + eps one = 𝟙 :=
    (eps_succ_add (K := Q) o).trans eps_zero
  rw [hhalf, hunit] at he
  exact double_ne_one _ he.symm

inductive SingleCount : List TreeN → Prop where
  | here (ns : List TreeN) (h : ∀ n ∈ ns, n = o) : SingleCount (one :: ns)
  | later (ns : List TreeN) (h : SingleCount ns) : SingleCount (o :: ns)

theorem single_of_sum_one (ns : List TreeN) (h : sumCounts ns = one) : SingleCount ns := by
  induction ns with
  | nil => cases h
  | cons n ns ih =>
    change n + sumCounts ns = one at h
    cases add_eq_one_cases n (sumCounts ns) h with
    | inl h =>
      rw [h.1]
      exact SingleCount.later ns (ih h.2)
    | inr h =>
      rw [h.1]
      exact SingleCount.here ns (sumCounts_zero_entries ns h.2)

end LocalStar.Rootless.DiscreteResourceDraft

open CSR CRing TField TOField
namespace LocalStar.Rootless.SharedResidueScanDraft

local notation "o" => TreeN.zero
local notation "one" => TreeN.one
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

abbrev countSum := DiscreteResourceDraft.sumCounts

def scan (r : Q) : List Q → List TreeN × Q
  | [] => ([],r)
  | a :: xs =>
    let t := ffDRPUnitCount (r+a)
    let v := scan t.2 xs
    (t.1 :: v.1,v.2)

theorem scan_train (r : Q) (xs : List Q) :
    (countSum (scan r xs).1,(scan r xs).2) = ffDRPCountTrain r xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    let t := ffDRPUnitCount (r+a)
    have he := ih t.2
    change (t.1+countSum (scan t.2 xs).1,(scan t.2 xs).2) =
      (t.1+(ffDRPCountTrain t.2 xs).1,(ffDRPCountTrain t.2 xs).2)
    exact congrArg (fun v : TreeN × Q => (t.1 + v.1, v.2)) he

theorem scan_length (r : Q) (xs : List Q) :
    LocalStar.countL (scan r xs).1 = LocalStar.countL xs := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    change TreeN.succ (LocalStar.countL (scan (ffDRPUnitCount (r+a)).2 xs).1) = TreeN.succ (LocalStar.countL xs)
    exact congrArg TreeN.succ (ih _)

theorem scan_unit_budget (r : Q) (xs : List Q)
    (hr : 𝟘 ≤ r) (hr' : r < 𝟙) (hx : ∀ a ∈ xs, 𝟘 ≤ a)
    (hs : ffDRPCountInputSum xs = 𝟙) :
    countSum (scan r xs).1 = one ∧ (scan r xs).2 = r := by
  have hb := ff_drp_count_train_balance xs r hr hr' hx
  rw [← scan_train r xs] at hb
  have he : cn (countSum (scan r xs).1) + (scan r xs).2 = cn one + r := by
    rw [hb.1, hs, natCast_one, add_comm r 𝟙]
  exact ff_drp_residue_rep_unique _ _ _ _ hb.2.1 hb.2.2 hr hr' he

theorem scan_single (r : Q) (xs : List Q)
    (hr : 𝟘 ≤ r) (hr' : r < 𝟙) (hx : ∀ a ∈ xs, 𝟘 ≤ a)
    (hs : ffDRPCountInputSum xs = 𝟙) :
    DiscreteResourceDraft.SingleCount (scan r xs).1 :=
  DiscreteResourceDraft.single_of_sum_one _ (scan_unit_budget r xs hr hr' hx hs).1

theorem scan_append (r : Q) (xs ys : List Q) :
    scan r (xs ++ ys) =
      ((scan r xs).1 ++ (scan (scan r xs).2 ys).1, (scan (scan r xs).2 ys).2) := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih =>
    let t := ffDRPUnitCount (r+a)
    have he := ih t.2
    change (t.1 :: (scan t.2 (xs ++ ys)).1, (scan t.2 (xs ++ ys)).2) =
      (t.1 :: ((scan t.2 xs).1 ++ (scan (scan t.2 xs).2 ys).1), (scan (scan t.2 xs).2 ys).2)
    rw [he]

theorem scan_group_count (r : Q) (xs : List Q)
    (hr : 𝟘 ≤ r) (hr' : r < 𝟙) (hx : ∀ a ∈ xs, 𝟘 ≤ a) :
    ffDRPUnitCount (r+ffDRPCountInputSum xs) =
      (countSum (scan r xs).1,(scan r xs).2) := by
  have hb := ff_drp_count_train_balance xs r hr hr' hx
  rw [← scan_train r xs] at hb
  have hnon : 𝟘 ≤ r+ffDRPCountInputSum xs := by
    rw [← hb.1]
    have h := TOField.add_le_add (TOField.natCast_nonneg (K := Q) (countSum (scan r xs).1)) hb.2.1
    rw [zero_add] at h
    exact h
  exact ff_drp_unit_count_calibrate _ hnon _ _ hb.2.1 hb.2.2 hb.1

theorem scan_cycle_covariant (r : Q) (xs ys : List Q)
    (hr : 𝟘 ≤ r) (hr' : r < 𝟙) (hx : ∀ a ∈ xs ++ ys, 𝟘 ≤ a)
    (hs : ffDRPCountInputSum (xs ++ ys) = 𝟙) :
    let t := (scan r xs).2
    scan t (ys ++ xs) = ((scan t ys).1 ++ (scan r xs).1,t) := by
  dsimp only
  have he := (scan_unit_budget r (xs ++ ys) hr hr' hx hs).2
  rw [scan_append] at he
  change (scan (scan r xs).2 ys).2 = r at he
  rw [scan_append,he]

theorem residue_forgets_unit_carry (r : Q) (xs : List Q)
    (hr : 𝟘 ≤ r) (hr' : r < 𝟙) (hx : ∀ a ∈ xs, 𝟘 ≤ a)
    (hs : ffDRPCountInputSum xs = 𝟙) :
    (scan r []).2 = (scan r xs).2 ∧
      countSum (scan r []).1 ≠ countSum (scan r xs).1 := by
  obtain ⟨hc,he⟩ := scan_unit_budget r xs hr hr' hx hs
  constructor
  · change r = (scan r xs).2
    exact he.symm
  · change o ≠ countSum (scan r xs).1
    rw [hc]
    exact fun h => TreeN.succ_ne_zero o h.symm

end LocalStar.Rootless.SharedResidueScanDraft
