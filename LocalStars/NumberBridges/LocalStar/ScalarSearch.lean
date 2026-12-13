module

public import TreeAnalysis.PathMax

@[expose] public section

/-!
# Task 08 — §A. Finite search with proved termination, and a pairing decoder on `TreeN`

Two choice-free combinatorial tools used by the scalar approximation mechanism (`ScalarApprox`).

* **Unbounded search** `searchFirst p h`: for a Boolean test `p : TreeN → Bool` and a *proof*
  `h : ∃ n, p n = true`, returns an explicit `n` with `p n = true`.  The search walks
  `k, k+1, k+2, …`; termination is the accessibility predicate `Acc (Step p) k`, which is
  *derived* from `h` (`acc_of_exists`).  This is the usual constructive search: a propositional
  existence statement about a **decidable** predicate yields data.  It is not a choice principle.
* **Pairing decoder** `pairDec : TreeN → TreeN × TreeN` (diagonal enumeration
  `(0,0), (1,0), (0,1), (2,0), (1,1), (0,2), …`, defined by structural recursion).  It is
  surjective (`pairDec_surj`) and its second coordinate never exceeds its argument
  (`pairDec_snd_le`).
-/

open TreeN (PathLT PathLE succ maxN)

namespace LocalStar

namespace Scalar

/-! ## Unbounded search -/

/-- One step of the search: move from `n` to `n+1` when `p n` fails. -/
def Step (p : TreeN → Bool) (m n : TreeN) : Prop := m = succ n ∧ p n = false

/-- A search position together with its accessibility certificate. -/
structure SearchPt (p : TreeN → Bool) where
  pt : TreeN
  acc : Acc (Step p) pt

theorem searchPt_acc (p : TreeN → Bool) (k : TreeN) (h : Acc (Step p) k) :
    ∀ hk : Acc (Step p) k, Acc (fun x y : SearchPt p => Step p x.pt y.pt) ⟨k, hk⟩ := by
  induction h with
  | intro k _ ih =>
    intro hk
    refine Acc.intro _ (fun y hy => ?_)
    obtain ⟨m, hm⟩ := y
    exact ih m hy hm

theorem searchPt_wf (p : TreeN → Bool) :
    WellFounded (fun x y : SearchPt p => Step p x.pt y.pt) :=
  ⟨fun x => searchPt_acc p x.pt x.acc x.acc⟩

instance (p : TreeN → Bool) : WellFoundedRelation (SearchPt p) := ⟨_, searchPt_wf p⟩

section SearchDef

variable (p : TreeN → Bool)

/-- **Search from a position**: the first `n` reached from `x.pt` upwards with `p n = true`,
together with a certificate that it lies above the starting point. -/
def searchFrom (x : SearchPt p) : {n : TreeN // p n = true ∧ ∃ d, n = d + x.pt} :=
  match hk : p x.pt with
  | true => ⟨x.pt, hk, TreeN.zero, rfl⟩
  | false =>
    let r := searchFrom ⟨succ x.pt, x.acc.inv ⟨rfl, hk⟩⟩
    ⟨r.1, r.2.1, by
      obtain ⟨d, hd⟩ := r.2.2
      exact ⟨succ d, by rw [hd, TreeN.add_succ]; rfl⟩⟩
termination_by x
decreasing_by exact ⟨rfl, hk⟩

end SearchDef

/-- Accessibility from a witness lying `d` steps above the start. -/
theorem acc_of_true (p : TreeN → Bool) : ∀ d k : TreeN, p (d + k) = true → Acc (Step p) k := by
  intro d
  induction d with
  | nil =>
    intro k hk
    refine Acc.intro _ (fun m hm => ?_)
    have h2 : p k = false := hm.2
    have h1 : p k = true := hk
    rw [h1] at h2
    exact Bool.noConfusion h2
  | cons c d ih =>
    intro k hk
    refine Acc.intro _ (fun m hm => ?_)
    rw [hm.1]
    apply ih
    rw [TreeN.add_succ]
    rw [UnaryPath.cons_eq_extend] at hk
    exact hk

/-- **Termination certificate from a propositional witness.** -/
theorem acc_of_exists (p : TreeN → Bool) (h : ∃ n, p n = true) : Acc (Step p) TreeN.zero := by
  obtain ⟨n, hn⟩ := h
  apply acc_of_true p n TreeN.zero
  rw [TreeN.add_zero]
  exact hn

/-- **Search with proved termination**: an explicit `n` with `p n = true`, computed from a
proof that one exists. -/
def searchFirst (p : TreeN → Bool) (h : ∃ n, p n = true) : TreeN :=
  (searchFrom p ⟨TreeN.zero, acc_of_exists p h⟩).1

theorem searchFirst_spec (p : TreeN → Bool) (h : ∃ n, p n = true) : p (searchFirst p h) = true :=
  (searchFrom p ⟨TreeN.zero, acc_of_exists p h⟩).2.1

/-- Search starting at `k`; the result lies above `k`. -/
def searchAbove (p : TreeN → Bool) (k : TreeN) (h : ∃ d, p (d + k) = true) : TreeN :=
  (searchFrom p ⟨k, by obtain ⟨d, hd⟩ := h; exact acc_of_true p d k hd⟩).1

theorem searchAbove_spec (p : TreeN → Bool) (k : TreeN) (h : ∃ d, p (d + k) = true) :
    p (searchAbove p k h) = true ∧ PathLE k (searchAbove p k h) := by
  refine ⟨(searchFrom p _).2.1, ?_⟩
  obtain ⟨d, hd⟩ := (searchFrom p ⟨k, by obtain ⟨d, hd⟩ := h; exact acc_of_true p d k hd⟩).2.2
  show PathLE k (searchFrom p _).1
  rw [hd, TreeN.add_comm]
  exact TreeN.le_add k d

/-! ## Pairing decoder -/

/-- One diagonal step: `(0, b) ↦ (b+1, 0)` and `(a+1, b) ↦ (a, b+1)`. -/
def pairStep : TreeN × TreeN → TreeN × TreeN
  | ([], b) => (succ b, TreeN.zero)
  | (_ :: a, b) => (a, succ b)

/-- The diagonal enumeration of pairs (structural recursion). -/
def pairDec : TreeN → TreeN × TreeN
  | [] => (TreeN.zero, TreeN.zero)
  | _ :: m => pairStep (pairDec m)

theorem pairDec_succ (m : TreeN) : pairDec (succ m) = pairStep (pairDec m) := rfl

theorem pairDec_shift : ∀ k a b : TreeN, (∃ m, pairDec m = (k + a, b)) →
    ∃ m, pairDec m = (a, k + b) := by
  intro k
  induction k with
  | nil => intro a b h; exact h
  | cons c k ih =>
    intro a b h
    obtain ⟨m, hm⟩ := h
    have h1 : pairDec (succ m) = (k + a, succ b) := by
      rw [pairDec_succ, hm]
      rfl
    obtain ⟨m', hm'⟩ := ih a (succ b) ⟨succ m, h1⟩
    refine ⟨m', ?_⟩
    rw [hm', TreeN.add_succ, UnaryPath.cons_eq_extend]
    rfl

theorem pairDec_diag (s : TreeN) : ∃ m, pairDec m = (s, TreeN.zero) := by
  induction s with
  | nil => exact ⟨[], rfl⟩
  | cons c s ih =>
    obtain ⟨m, hm⟩ := ih
    have h0 : pairDec m = (s + TreeN.zero, TreeN.zero) := by rw [TreeN.add_zero]; exact hm
    obtain ⟨m', hm'⟩ := pairDec_shift s TreeN.zero TreeN.zero ⟨m, h0⟩
    refine ⟨succ m', ?_⟩
    rw [pairDec_succ, hm', TreeN.add_zero, UnaryPath.cons_eq_extend]
    rfl

/-- **Surjectivity of the pairing decoder** (`Prop`-level). -/
theorem pairDec_surj (i j : TreeN) : ∃ m, pairDec m = (i, j) := by
  obtain ⟨m, hm⟩ := pairDec_diag (j + i)
  obtain ⟨m', hm'⟩ := pairDec_shift j i TreeN.zero ⟨m, hm⟩
  refine ⟨m', ?_⟩
  rw [hm', TreeN.add_zero]

theorem le_succ_of_le {a b : TreeN} (h : PathLE a b) : PathLE a (succ b) :=
  TreeN.le_trans h (TreeN.le_succ b)

/-- Both coordinates of `pairDec m` are at most `m`. -/
theorem pairDec_le (m : TreeN) : PathLE (pairDec m).1 m ∧ PathLE (pairDec m).2 m := by
  induction m with
  | nil => exact ⟨TreeN.zero_le _, TreeN.zero_le _⟩
  | cons c m ih =>
    rw [UnaryPath.cons_eq_extend]
    show PathLE (pairStep (pairDec m)).1 (succ m) ∧ PathLE (pairStep (pairDec m)).2 (succ m)
    obtain ⟨h1, h2⟩ := ih
    revert h1 h2
    cases pairDec m with
    | mk a b =>
      intro h1 h2
      cases a with
      | nil => exact ⟨PathLE.succ_le _ _ h2, TreeN.zero_le _⟩
      | cons d a =>
        refine ⟨le_succ_of_le (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_cons_self d a)) h1), ?_⟩
        exact PathLE.succ_le _ _ h2

theorem pairDec_snd_le (m : TreeN) : PathLE (pairDec m).2 m := (pairDec_le m).2

/-- Boolean test "the first coordinate of `pairDec m` is `i`". -/
def fstIs (i m : TreeN) : Bool := @decide ((pairDec m).1 = i) (TreeN.decEq _ _)

theorem fstIs_spec {i m : TreeN} (h : fstIs i m = true) : (pairDec m).1 = i :=
  @of_decide_eq_true _ (TreeN.decEq _ _) h

theorem fstIs_of_eq {i m : TreeN} (h : (pairDec m).1 = i) : fstIs i m = true :=
  @decide_eq_true _ (TreeN.decEq _ _) h

end Scalar

end LocalStar

end
