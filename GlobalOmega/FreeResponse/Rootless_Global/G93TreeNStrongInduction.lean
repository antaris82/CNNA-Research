import TreeNumbers.PathOrder

/-- Strong induction on intrinsic unary paths without mapping the measure
    through any standard number carrier or importing external arithmetic. -/
theorem omegaTreeN_strong_induction (P : TreeN → Prop)
    (hstep : ∀ n, (∀ m, TreeN.PathLT m n → P m) → P n) :
    ∀ n, P n := by
  have h : ∀ n, P n ∧ ∀ m, TreeN.PathLT m n → P m := by
    intro n
    induction n with
    | nil =>
        have hless : ∀ m, TreeN.PathLT m TreeN.zero → P m := by
          intro m hm
          exact (TreeN.not_lt_zero m hm).elim
        exact ⟨hstep TreeN.zero hless, hless⟩
    | cons c n ih =>
        have hless : ∀ m, TreeN.PathLT m (c :: n) → P m := by
          intro m hm
          have hle : TreeN.PathLE m n := by
            rw [UnaryPath.cons_eq_extend c n] at hm
            exact TreeN.le_of_lt_succ hm
          cases TreeN.eq_or_lt_of_le hle with
          | inl he =>
              rw [he]
              exact ih.1
          | inr hlt => exact ih.2 m hlt
        exact ⟨hstep (c :: n) hless, hless⟩
  intro n
  exact (h n).1
