import TreeAnalysis.RationalOrder
-- CL-59 (claim 700f5e22a8964e8b9dfd6d9a75314d8d): accepted candidate C59ArchLeast.lean, body verbatim.

open CSR CRing TField TOField
namespace TreeQ

variable {α : Type} [TwoLetters α]

theorem archQ_test_below (x : TreeQ α) {n : TreeN} (h : TreeN.PathLT n (archQ x)) :
    archTest x n = false := by
  revert h
  induction x using ind_mk with
  | h t =>
    intro h
    exact (findFirst_spec (archTest (mk t)) (TriplePath.numer t).pos).1 n h

theorem archQ_upper (x : TreeQ α) : x ≤ natCast (archQ x) :=
  archQ_spec x

theorem archQ_le_iff_bound (x : TreeQ α) (n : TreeN) :
    TreeN.PathLE (archQ x) n ↔ x ≤ natCast n := by
  constructor
  · intro h
    exact le_trans (archQ_upper x) (natCast_le h)
  · intro h
    rcases TreeN.le_or_lt (archQ x) n with hl | ht
    · exact hl
    · have htrue : archTest x n = true := h
      rw [archQ_test_below x ht] at htrue
      cases htrue

theorem archQ_lt_iff_below (x : TreeQ α) (n : TreeN) :
    TreeN.PathLT n (archQ x) ↔ natCast n < x := by
  constructor
  · intro h hb
    exact TreeN.not_lt_of_le ((archQ_le_iff_bound x n).mpr hb) h
  · intro h
    rcases TreeN.le_or_lt (archQ x) n with hl | ht
    · exact (h ((archQ_le_iff_bound x n).mp hl)).elim
    · exact ht

theorem archQ_zero_iff_nonpos (x : TreeQ α) : archQ x = TreeN.zero ↔ x ≤ 𝟘 := by
  have he := archQ_le_iff_bound x TreeN.zero
  change TreeN.PathLE (archQ x) TreeN.zero ↔ x ≤ 𝟘 at he
  constructor
  · intro h
    exact he.mp (h.symm ▸ TreeN.le_refl _)
  · intro h
    exact TreeN.le_antisymm (he.mpr h) (TreeN.zero_le _)

theorem archQ_succ_iff_interval (x : TreeQ α) (n : TreeN) :
    archQ x = TreeN.succ n ↔ natCast n < x ∧ x ≤ natCast (TreeN.succ n) := by
  constructor
  · intro h
    refine ⟨(archQ_lt_iff_below x n).mp ?_,(archQ_le_iff_bound x _).mp ?_⟩
    · rw [h]; exact TreeN.lt_succ_self _
    · rw [h]; exact TreeN.le_refl _
  · intro h
    exact TreeN.le_antisymm ((archQ_le_iff_bound x _).mpr h.2)
      (TreeN.succ_le_of_lt ((archQ_lt_iff_below x n).mpr h.1))

theorem archQ_native_cast (n : TreeN) : archQ (α := α) (natCast n) = n :=
  TreeN.le_antisymm ((archQ_le_iff_bound _ n).mpr (le_refl _))
    (pathLE_of_natCast_le (archQ_upper (natCast n)))

theorem archQ_order_mono {x y : TreeQ α} (h : x ≤ y) :
    TreeN.PathLE (archQ x) (archQ y) :=
  (archQ_le_iff_bound _ _).mpr (le_trans h (archQ_upper y))

theorem archQ_least_unique (x : TreeQ α) (n : TreeN)
    (hu : x ≤ natCast n) (hl : ∀ m, x ≤ natCast m → TreeN.PathLE n m) :
    archQ x = n :=
  TreeN.le_antisymm ((archQ_le_iff_bound _ _).mpr hu) (hl _ (archQ_upper x))

theorem archQ_add_bound (x y : TreeQ α) :
    TreeN.PathLE (archQ (x+y)) (archQ x + archQ y) := by
  apply (archQ_le_iff_bound _ _).mpr
  rw [natCast_add]
  exact le_trans (add_le_add_right y (archQ_upper x))
    (add_le_add_left (natCast (archQ x)) (archQ_upper y))


theorem archQ_test_order (x : TreeQ α) (n : TreeN) :
    archTest x n = decide (x ≤ natCast n) := by
  by_cases h : x ≤ natCast n
  · rw [decide_eq_true h]
    exact h
  · rw [decide_eq_false h]
    cases he : archTest x n with
    | false => rfl
    | true => exact (h he).elim

theorem archQ_search_independent (x : TreeQ α) (f : TreeN) (hf : x ≤ natCast f) :
    findFirst (fun n => decide (x ≤ natCast n)) f = archQ x := by
  have he : (fun n => decide (x ≤ natCast n)) = archTest x :=
    funext (fun n => (archQ_test_order x n).symm)
  rw [he]
  revert hf
  induction x using ind_mk with
  | h t =>
    intro hf
    exact findFirst_eq hf (archTest_raw t)

theorem archQ_unit_interval (x : TreeQ α) (h : 𝟘 < x) (hb : x ≤ 𝟙) :
    archQ x = TreeN.one := by
  apply (archQ_succ_iff_interval x TreeN.zero).mpr
  exact ⟨h,by rw [show TreeN.succ TreeN.zero = TreeN.one from rfl,natCast_one]; exact hb⟩

end TreeQ

