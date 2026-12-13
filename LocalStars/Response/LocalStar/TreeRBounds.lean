module

public import TreeAnalysis.CompletenessScope

@[expose] public section

/-!
# Task 31 — small order estimates for the existing real carrier `TreeR K`

Generic helper lemmas (no new number system, no new order): eventual rational bounds on a
representative give bounds on its class, `0 ≤ x ≤ eps k` for all `k` forces `x = 0`, and a strict
upper bound by a rational leaves a dyadic margin.  They are used by the barycentric completion
(`LocalStar.BarycentricCompletion`) for the completed `TreeR QStar`-valued distance and its metric
topology.
-/

open CSR CRing
open TreeN (PathLE PathLT succ maxN)

namespace LocalStar

namespace RBound

open TOField TreeR

variable {K : Type} [TOField K]

/-- Eventual rational upper bound of a representative bounds its class. -/
theorem mkR_le_ofQ (c : CSeq K) {q : K} (N : TreeN) (h : ∀ n, PathLE N n → c.seq n ≤ q) :
    mkR c ≤ ofQ q := by
  show RNonneg (ofQ q + -mkR c)
  apply rnonneg_mk (c := addSeq (constSeq q) (negSeq c))
  apply seqNonneg_of_eventually_nonneg N
  intro n hn
  show 𝟘 ≤ q + -c.seq n
  exact sub_nonneg_of_le (h n hn)

/-- Eventual rational lower bound of a representative bounds its class. -/
theorem ofQ_le_mkR (c : CSeq K) {q : K} (N : TreeN) (h : ∀ n, PathLE N n → q ≤ c.seq n) :
    ofQ q ≤ mkR c := by
  show RNonneg (mkR c + -ofQ q)
  apply rnonneg_mk (c := addSeq c (negSeq (constSeq q)))
  apply seqNonneg_of_eventually_nonneg N
  intro n hn
  show 𝟘 ≤ c.seq n + -q
  exact sub_nonneg_of_le (h n hn)

/-- Eventual termwise comparison of representatives compares the classes. -/
theorem mkR_le_mkR (a c : CSeq K) (N : TreeN) (h : ∀ n, PathLE N n → a.seq n ≤ c.seq n) :
    mkR a ≤ mkR c := by
  show RNonneg (mkR c + -mkR a)
  apply rnonneg_mk (c := addSeq c (negSeq a))
  apply seqNonneg_of_eventually_nonneg N
  intro n hn
  show 𝟘 ≤ c.seq n + -a.seq n
  exact sub_nonneg_of_le (h n hn)

/-- A representative with nonnegative terms has a nonnegative class. -/
theorem zero_le_mkR (c : CSeq K) (h : ∀ n, 𝟘 ≤ c.seq n) : (𝟘 : TreeR K) ≤ mkR c :=
  ofQ_le_mkR c TreeN.zero (fun n _ => h n)

/-- A real between `0` and every dyadic precision is `0`. -/
theorem eq_zero_of_le_eps {x : TreeR K} (h0 : 𝟘 ≤ x) (h : ∀ k, x ≤ ofQ (eps k)) : x = 𝟘 :=
  TreeR.le_antisymm (le_of_forall_le_add_eps fun k => by rw [CSR.zero_add]; exact h k) h0

/-- A real strictly below a rational leaves a dyadic margin. -/
theorem exists_margin {x : TreeR K} {e : K} (h : x < ofQ e) :
    ∃ j : TreeN, x + ofQ (eps j) < ofQ e := by
  obtain ⟨q, hxq, hqe⟩ := exists_rat_between h
  have hq : q < e := lt_of_ofQ_lt hqe
  have hpos : 𝟘 < e + -q := by
    have h1 := TOField.add_lt_add_right (-q) hq
    rw [add_neg_cancel] at h1
    exact h1
  obtain ⟨j, hj⟩ := exists_eps_lt hpos
  refine ⟨j, TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right (ofQ (eps j)) hxq) ?_⟩
  rw [← ofQ_add]
  apply ofQ_le_ofQ
  have h2 := TOField.add_le_add_left q (TOField.le_of_lt hj)
  rw [add_left_comm, add_neg_cancel, add_zero] at h2
  exact h2

/-- Adding two rational upper bounds. -/
theorem add_le_ofQ_add {x y : TreeR K} {p q : K} (hx : x ≤ ofQ p) (hy : y ≤ ofQ q) :
    x + y ≤ ofQ (p + q) := by
  rw [ofQ_add]
  exact TreeR.add_le_add hx hy

/-- Strict and weak rational upper bounds add to a strict one. -/
theorem add_lt_ofQ_add {x y : TreeR K} {p q : K} (hx : x < ofQ p) (hy : y ≤ ofQ q) :
    x + y < ofQ (p + q) := by
  rw [ofQ_add]
  exact TreeR.lt_of_lt_of_le (TreeR.add_lt_add_right y hx) (TreeR.add_le_add_left (ofQ p) hy)

/-- Two halves of a dyadic precision. -/
theorem le_eps_of_halves {x y : TreeR K} {k : TreeN} (hx : x ≤ ofQ (eps (succ k)))
    (hy : y ≤ ofQ (eps (succ k))) : x + y ≤ ofQ (eps k) := by
  have h := add_le_ofQ_add hx hy
  rw [eps_succ_add] at h
  exact h

end RBound

end LocalStar

end
