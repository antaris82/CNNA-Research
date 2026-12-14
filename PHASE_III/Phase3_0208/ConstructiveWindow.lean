import TreeAnalysis.RealOrderApartness
import TreeAnalysis.RationalOrder
import TreeAnalysis.PathMax
-- CL-42 (claim c25a192a6c0d48d09c6e2893fd9fb762): accepted candidate ConstructiveWindow.lean, body verbatim.

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

abbrev CL42Real := TreeR QStar

def cl42Precision (k : TreeN) : CL42Real := TreeR.ofQ (eps (K := QStar) k)

def cl42Ledger (a : CL42Real) (d : QStar) (j : TreeN) : CL42Real :=
  a + TreeR.ofQ d * TreeR.natR j

theorem cl42_ledger_zero (a : CL42Real) (d : QStar) : cl42Ledger a d TreeN.zero = a := by
  have h : TreeR.natR (K := QStar) TreeN.zero = 𝟘 := by
    change TreeR.ofQ (𝟘 : QStar) = 𝟘
    exact TreeR.ofQ_zero
  rw [cl42Ledger,h,mul_zero,add_zero]

theorem cl42_ledger_succ (a : CL42Real) (d : QStar) (j : TreeN) :
    cl42Ledger a d (TreeN.succ j) = cl42Ledger a d j + TreeR.ofQ d := by
  have hj : TreeN.succ j = TreeN.one + j := rfl
  unfold cl42Ledger
  rw [hj,TreeR.natR_add,TreeR.natR_one,left_distrib,mul_one,← add_assoc,add_comm a,
    add_assoc,add_comm (TreeR.ofQ d)]

theorem cl42_bound_crossed (M a : CL42Real) (d : QStar) (hd : 𝟘 < d) :
    ∃ J : TreeN, M < cl42Ledger a d J := by
  have hdr : (𝟘 : CL42Real) < TreeR.ofQ d := by
    rw [← TreeR.ofQ_zero (K := QStar)]
    exact TreeR.ofQ_lt_ofQ hd
  obtain ⟨J,hJ⟩ := TreeR.archimedean (TreeR.ofQ (inv d) * (M + -a))
  have hh := TreeR.mul_lt_mul_of_pos_left hdr hJ
  have hi : TreeR.ofQ d * TreeR.ofQ (inv d) = (𝟙 : CL42Real) := by
    rw [← TreeR.ofQ_mul,mul_inv_cancel' (fun e => TOField.ne_of_lt hd e.symm),TreeR.ofQ_one]
  rw [← mul_assoc,hi,one_mul] at hh
  have hg := TreeR.add_lt_add_right a hh
  rw [add_assoc,neg_add_cancel,add_zero,add_comm _ a] at hg
  exact ⟨J,hg⟩

private theorem cl42_add_lt_left (a : CL42Real) {x y : CL42Real} (h : x < y) : a+x < a+y := by
  rw [add_comm a x,add_comm a y]
  exact TreeR.add_lt_add_right a h

theorem cl42_half_precision_lt (k : TreeN) : cl42Precision (TreeN.succ k) < cl42Precision k :=
  TreeR.ofQ_lt_ofQ (eps_succ_lt (K := QStar) k)

theorem cl42_supplied_not_le_gain (x y : CL42Real) (k : TreeN)
    (h : ¬ y ≤ x + cl42Precision k) : x + cl42Precision (TreeN.succ k) < y := by
  rcases TreeR.lt_cotrans y (cl42_add_lt_left x (cl42_half_precision_lt k)) with h₁ | h₂
  · exact h₁
  · exact (h (TreeR.le_of_lt h₂)).elim

theorem cl42_finite_gain_witnesses (f : TreeN → CL42Real) (s : TreeN)
    (d : QStar) (h : ∀ i, ∃ n, f i + TreeR.ofQ d < f n) (J : TreeN) :
    ∃ n, cl42Ledger (f s) d J ≤ f n := by
  induction J with
  | nil =>
    refine ⟨s,?_⟩
    change cl42Ledger (f s) d TreeN.zero ≤ f s
    rw [cl42_ledger_zero]
    exact TreeR.le_refl _
  | cons c j ih =>
    cases c
    obtain ⟨i,hi⟩ := ih
    obtain ⟨n,hn⟩ := h i
    refine ⟨n,?_⟩
    change cl42Ledger (f s) d (TreeN.succ j) ≤ f n
    rw [cl42_ledger_succ]
    exact TreeR.le_trans (TreeR.add_le_add_right (TreeR.ofQ d) hi) (TreeR.le_of_lt hn)

theorem cl42_bounded_no_certificate (f : TreeN → CL42Real) (M : CL42Real)
    (hb : ∀ n, f n ≤ M) :
    ¬ (∃ k : TreeN, ∀ i : TreeN, ∃ n : TreeN, ¬ f n ≤ f i + cl42Precision k) := by
  rintro ⟨k,hk⟩
  let d : QStar := eps (TreeN.succ k)
  have hg : ∀ i, ∃ n, f i + TreeR.ofQ d < f n := by
    intro i
    obtain ⟨n,hn⟩ := hk i
    exact ⟨n,cl42_supplied_not_le_gain (f i) (f n) k hn⟩
  obtain ⟨J,hJ⟩ := cl42_bound_crossed M (f TreeN.zero) d (eps_pos _)
  obtain ⟨n,hn⟩ := cl42_finite_gain_witnesses f TreeN.zero d hg J
  exact (TreeR.lt_irrefl M) (TreeR.lt_of_lt_of_le hJ (TreeR.le_trans hn (hb n)))

def cl42Window (H : TreeN → TreeN) (s : TreeN) : TreeN → TreeN
  | [] => s
  | _::j =>
    let i := cl42Window H s j
    TreeN.maxN i (H i)

theorem cl42_window_low_or_gain (f : TreeN → CL42Real) (H : TreeN → TreeN) (s k J : TreeN) :
    (∃ j, TreeN.PathLT j J ∧ f (cl42Window H s (TreeN.succ j)) <
      f (cl42Window H s j) + cl42Precision k) ∨
    cl42Ledger (f s) (eps (TreeN.succ k)) J ≤ f (cl42Window H s J) := by
  induction J with
  | nil =>
    apply Or.inr
    change cl42Ledger (f s) _ TreeN.zero ≤ f s
    rw [cl42_ledger_zero]
    exact TreeR.le_refl _
  | cons c j ih =>
    cases c
    rcases ih with ⟨i,hi,hd⟩ | he
    · exact Or.inl ⟨i,TreeN.lt_succ_of_le (TreeN.le_of_lt hi),hd⟩
    · let u := f (cl42Window H s j)
      let v := f (cl42Window H s (TreeN.succ j))
      rcases TreeR.lt_cotrans v (cl42_add_lt_left u (cl42_half_precision_lt k)) with hs | hs
      · apply Or.inr
        change cl42Ledger (f s) _ (TreeN.succ j) ≤ v
        rw [cl42_ledger_succ]
        exact TreeR.le_trans (TreeR.add_le_add_right _ he) (TreeR.le_of_lt hs)
      · exact Or.inl ⟨j,TreeN.lt_succ_self j,hs⟩

theorem cl42_window_with_budget (f : TreeN → CL42Real) (H : TreeN → TreeN) (s k J : TreeN)
    (M : CL42Real) (hb : ∀ n, f n ≤ M)
    (hJ : M < cl42Ledger (f s) (eps (TreeN.succ k)) J) :
    ∃ j, TreeN.PathLT j J ∧ f (cl42Window H s (TreeN.succ j)) <
      f (cl42Window H s j) + cl42Precision k := by
  rcases cl42_window_low_or_gain f H s k J with h | h
  · exact h
  · exact ((TreeR.lt_irrefl M) (TreeR.lt_of_lt_of_le hJ
      (TreeR.le_trans h (hb (cl42Window H s J))))).elim

theorem cl42_finite_pairwise_window (f : TreeN → CL42Real) (H : TreeN → TreeN) (s k J : TreeN)
    (M : CL42Real) (hb : ∀ n, f n ≤ M)
    (hm : ∀ i j, TreeN.PathLE i j → f i ≤ f j)
    (hJ : M < cl42Ledger (f s) (eps (TreeN.succ k)) J) :
    ∃ j, TreeN.PathLT j J ∧ ∀ u v : TreeN,
      TreeN.PathLE (cl42Window H s j) u →
      TreeN.PathLE v (cl42Window H s (TreeN.succ j)) →
      f v < f u + cl42Precision k := by
  obtain ⟨j,hj,h⟩ := cl42_window_with_budget f H s k J M hb hJ
  exact ⟨j,hj,fun u v hu hv => TreeR.lt_of_lt_of_le (TreeR.lt_of_le_of_lt (hm _ _ hv) h)
    (TreeR.add_le_add_right (cl42Precision k) (hm _ _ hu))⟩

theorem cl42_rational_budget (a M : QStar) (J k : TreeN)
    (h : M < a + eps (TreeN.succ k) * natCast J) :
    TreeR.ofQ M < cl42Ledger (TreeR.ofQ a) (eps (TreeN.succ k)) J := by
  have hh := TreeR.ofQ_lt_ofQ h
  rw [TreeR.ofQ_add,TreeR.ofQ_mul] at hh
  exact hh

theorem cl42_window_covers_horizon (H : TreeN → TreeN) (s j : TreeN) :
    TreeN.PathLE (cl42Window H s j) (cl42Window H s (TreeN.succ j)) ∧
    TreeN.PathLE (H (cl42Window H s j)) (cl42Window H s (TreeN.succ j)) :=
  ⟨TreeN.le_maxN_left _ _, TreeN.le_maxN_right _ _⟩

def cl42IntegerBudget (k b : TreeN) : TreeN :=
  twoPow (TreeN.succ k) * TreeN.succ b

theorem cl42_integer_budget_ledger (a : CL42Real) (k b : TreeN) :
    cl42Ledger a (eps (TreeN.succ k)) (cl42IntegerBudget k b) =
      a + TreeR.natR (TreeN.succ b) := by
  unfold cl42Ledger cl42IntegerBudget
  rw [TreeR.natR_mul,← mul_assoc]
  have h : TreeR.ofQ (eps (K := QStar) (TreeN.succ k)) *
      TreeR.natR (twoPow (TreeN.succ k)) = (𝟙 : CL42Real) := by
    unfold TreeR.natR
    rw [← TreeR.ofQ_mul,mul_comm,natCast_twoPow_mul_eps,TreeR.ofQ_one]
  rw [h,one_mul]

theorem cl42_integer_budget_sufficient (a M : CL42Real) (k b : TreeN)
    (hM : M ≤ a + TreeR.natR b) :
    M < cl42Ledger a (eps (TreeN.succ k)) (cl42IntegerBudget k b) := by
  rw [cl42_integer_budget_ledger]
  apply TreeR.lt_of_le_of_lt hM
  apply cl42_add_lt_left
  exact TreeR.ofQ_lt_ofQ (natCast_lt (TreeN.lt_succ_self b))

end LocalStar.Rootless
