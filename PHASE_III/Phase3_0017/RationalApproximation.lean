import Phase3_0016.TransferBounds
import TreeAnalysis.CompletenessStrength

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3q_finite_rat_approx {α : Type} [DecidableEq α] (I : List α) (a : α → TreeR QStar) (k : TreeN) :
    ∃ q : α → QStar, ∀ i, InL i I → TreeR.RClose (a i) (TreeR.ofQ (q i)) (eps k) := by
  induction I with
  | nil => exact ⟨fun _ => 𝟘,fun _ h => False.elim h⟩
  | cons i I ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨v,hv⟩ := TreeR.exists_rat_close (a i) k
    refine ⟨fun j => if j = i then v else q j,?_⟩
    intro j hj
    dsimp only
    by_cases h : j = i
    · rw [ite_eq_left h,h]; exact hv
    · rw [ite_eq_right h]; exact hq j (hj.resolve_left h)

theorem p3q_matrix_rat_approx (I K : List TreeN) (a : TreeN → TreeN → TreeR QStar) (k : TreeN) :
    ∃ q : TreeN → TreeN → QStar, ∀ i j, InL i I → InL j K → TreeR.RClose (a i j) (TreeR.ofQ (q i j)) (eps k) := by
  induction I with
  | nil => exact ⟨fun _ _ => 𝟘,fun _ _ h _ => False.elim h⟩
  | cons i I ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨v,hv⟩ := p3q_finite_rat_approx K (a i) k
    refine ⟨fun j l => if j = i then v l else q j l,?_⟩
    intro j l hj hl
    dsimp only
    by_cases h : j = i
    · rw [ite_eq_left h,h]; exact hv l hl
    · rw [ite_eq_right h]; exact hq j l (hj.resolve_left h) hl

private theorem p3q_neg_order_aux (a b e : TreeR QStar) (h : a ≤ b + e) : -b ≤ -a + e := by
  have h1 := TreeR.add_le_add_right (-b) h
  rw [add_comm b e,add_assoc,add_neg_cancel,add_zero] at h1
  have h2 := TreeR.add_le_add_left (-a) h1
  rw [← add_assoc,neg_add_cancel,zero_add] at h2
  exact h2

theorem p3q_rclose_neg (a b : TreeR QStar) (e : QStar) (h : TreeR.RClose a b e) : TreeR.RClose (-a) (-b) e :=
  ⟨p3q_neg_order_aux b a (TreeR.ofQ e) h.2,p3q_neg_order_aux a b (TreeR.ofQ e) h.1⟩

def p3qSkewRational (q : TreeN → TreeN → QStar) (i j : TreeN) : QStar :=
  if TreeN.PathLT i j then q i j else if TreeN.PathLT j i then -q j i else 𝟘

theorem p3q_skew_rational_diagonal (q : TreeN → TreeN → QStar) (i : TreeN) : p3qSkewRational q i i = 𝟘 := by
  unfold p3qSkewRational
  simp only [ite_eq_right (TreeN.lt_irrefl i)]

theorem p3q_skew_rational_forward (q : TreeN → TreeN → QStar) (i j : TreeN) (h : TreeN.PathLT i j) :
    p3qSkewRational q i j = q i j := by
  unfold p3qSkewRational
  rw [ite_eq_left h]

theorem p3q_skew_rational_reverse (q : TreeN → TreeN → QStar) (i j : TreeN) (h : TreeN.PathLT i j) :
    p3qSkewRational q j i = -q i j := by
  unfold p3qSkewRational
  rw [ite_eq_right (TreeN.not_lt_of_le (TreeN.le_of_lt h)),ite_eq_left h]

theorem p3q_skew_rational_skew (q : TreeN → TreeN → QStar) (i j : TreeN) : p3qSkewRational q i j = -p3qSkewRational q j i := by
  rcases TreeN.lt_or_eq_or_gt i j with h | h | h
  · rw [p3q_skew_rational_forward q i j h,p3q_skew_rational_reverse q i j h,neg_neg]
  · subst j; rw [p3q_skew_rational_diagonal,neg_zero]
  · rw [p3q_skew_rational_reverse q j i h,p3q_skew_rational_forward q j i h]

theorem p3q_skew_matrix_rat_approx (I : List TreeN) (a : TreeN → TreeN → TreeR QStar) (k : TreeN)
    (hs : ∀ i j, a i j = -a j i) (hz : ∀ i, a i i = 𝟘) :
    ∃ q : TreeN → TreeN → QStar, (∀ i j, q i j = -q j i) ∧ (∀ i, q i i = 𝟘) ∧
      ∀ i j, InL i I → InL j I → TreeR.RClose (a i j) (TreeR.ofQ (q i j)) (eps k) := by
  obtain ⟨q,hq⟩ := p3q_matrix_rat_approx I I a k
  refine ⟨p3qSkewRational q,p3q_skew_rational_skew q,p3q_skew_rational_diagonal q,?_⟩
  intro i j hi hj
  rcases TreeN.lt_or_eq_or_gt i j with h | h | h
  · rw [p3q_skew_rational_forward q i j h]; exact hq i j hi hj
  · subst j
    rw [p3q_skew_rational_diagonal,TreeR.ofQ_zero,hz]
    exact TreeR.rclose_self 𝟘 (eps k) (eps_nonneg k)
  · rw [p3q_skew_rational_reverse q j i h,TreeR.ofQ_neg,hs i j]
    exact p3q_rclose_neg _ _ _ (hq j i hj hi)

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "u" => p3iPairUnit o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ

theorem p3q_actual_skew_rat_approx (I : List TreeN) (T : V → V) (hs : ∀ A B, E (T A) B = -E A (T B)) (k : TreeN) :
    ∃ q : TreeN → TreeN → QStar, (∀ i j, q i j = -q j i) ∧ (∀ i, q i i = 𝟘) ∧
      ∀ i j, InL i I → InL j I → TreeR.RClose (c (T (u i)) j) (TreeR.ofQ (q i j)) (eps k) :=
  p3q_skew_matrix_rat_approx I (fun i j => c (T (u i)) j) k
    (p3n_skew_coeff o b x ρ T hs) (p3n_skew_diagonal o b x ρ T hs)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3q_finite_rat_approx
#print axioms LocalStar.Rootless.p3q_matrix_rat_approx
#print axioms LocalStar.Rootless.p3q_rclose_neg
#print axioms LocalStar.Rootless.p3qSkewRational
#print axioms LocalStar.Rootless.p3q_skew_rational_diagonal
#print axioms LocalStar.Rootless.p3q_skew_rational_forward
#print axioms LocalStar.Rootless.p3q_skew_rational_reverse
#print axioms LocalStar.Rootless.p3q_skew_rational_skew
#print axioms LocalStar.Rootless.p3q_skew_matrix_rat_approx
#print axioms LocalStar.Rootless.p3q_actual_skew_rat_approx
