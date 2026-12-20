import TreeAnalysis.RationalOrder
import LocalStar.PolyIdentity

open CSR CRing TField LocalStar.PolyId
namespace LocalStar.Rootless.SuccessorSquareGap

section Ordered
variable {K : Type} [TOField K]
open TOField

def square (x : K) : K := x*x

def cube (x : K) : K := x*x*x

def central (x : K) : K := square (cube x) + -square x + 𝟙

private theorem left_identity (x : K) :
    central x + -square (cube x + -𝟙) = square x * (x+x+ -𝟙) := by
    let X : PE := PE.var TreeN.zero
    let O : PE := PE.one
    let C := X*X*X
    have hc : polyCheck (C*C + -(X*X) + O + -((C + -O)*(C + -O)))
      ((X*X)*(X+X+ -O)) = true := by decide +kernel
    exact polyCheck_sound (lookup [x]) hc

private theorem right_identity (x : K) :
    square (cube x) + -central x = (x + -𝟙)*(x+𝟙) := by
    let X : PE := PE.var TreeN.zero
    let O : PE := PE.one
    let C := X*X*X
    have hc : polyCheck (C*C + -(C*C + -(X*X) + O)) ((X + -O)*(X+O)) = true := by decide +kernel
    exact polyCheck_sound (lookup [x]) hc

private theorem lt_of_diff_pos {a b : K} (h : 𝟘 < b + -a) : a < b := by
    have g := add_lt_add_right a h
    rw [zero_add, add_assoc, neg_add_cancel, add_zero] at g
    exact g

theorem square_bounds (x : K) (h : 𝟙 < x) :
    square (cube x + -𝟙) < central x ∧ central x < square (cube x) := by
    have hx : 𝟘 < x := lt_trans zero_lt_one h
    have hp : 𝟘 < x + -𝟙 := by
        have g := add_lt_add_right (-𝟙) h
        rw [add_neg_cancel] at g
        exact g
    have hs : 𝟘 < x + 𝟙 := by
        have g := add_lt_add_left x (zero_lt_one (K := K))
        rw [add_zero] at g
        exact lt_trans hx g
    have hd : 𝟘 < x+x+ -𝟙 := by
        rw [add_assoc]
        have g := add_lt_add_left x hp
        rw [add_zero] at g
        exact lt_trans hx g
    constructor
    · apply lt_of_diff_pos
      rw [left_identity]
      exact mul_pos (mul_pos hx hx) hd
    · apply lt_of_diff_pos
      rw [right_identity]
      exact mul_pos hp hs

theorem between_consecutive_path_squares (n : TreeN) (y : K)
    (lo : square (natCast (K := K) n) < y)
    (hi : y < square (natCast (K := K) (TreeN.succ n))) :
    ∀ k : TreeN, square (natCast (K := K) k) ≠ y := by
    intro k e
    unfold square at lo hi e
    cases TreeN.le_or_lt k n with
    | inl h =>
        have u : natCast (K := K) k ≤ natCast n := natCast_le h
        have g := mul_le_mul (natCast_nonneg (K := K) k) u (natCast_nonneg (K := K) k) u
        rw [e] at g
        exact lo g
    | inr h =>
        have u : natCast (K := K) (TreeN.succ n) ≤ natCast k :=
          natCast_le (TreeN.succ_le_of_lt h)
        have g := mul_le_mul (natCast_nonneg (K := K) (TreeN.succ n)) u
          (natCast_nonneg (K := K) (TreeN.succ n)) u
        rw [e] at g
        exact hi g

theorem square_start_no_path_square (a : TreeN) (h : TreeN.PathLT TreeN.one a) :
    ∀ k : TreeN, square (natCast (K := K) k) ≠ central (natCast (K := K) a) := by
    have ha := TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) h
    obtain ⟨n, hn⟩ := TreeN.pos_iff_succ (TreeN.mul_pos (TreeN.mul_pos ha ha) ha)
    have hc : cube (natCast (K := K) a) = natCast (TreeN.succ n) := by
        unfold cube
        rw [← natCast_mul, ← natCast_mul, hn]
    have hn' : natCast (K := K) (TreeN.succ n) + -𝟙 = natCast n := by
        rw [← TreeN.add_one, natCast_add, natCast_one, add_sub_cancel_right]
    have ho : (𝟙 : K) < natCast a := by
        rw [← natCast_one]
        exact natCast_lt h
    obtain ⟨lo, hi⟩ := square_bounds (natCast (K := K) a) ho
    rw [hc, hn'] at lo
    rw [hc] at hi
    exact between_consecutive_path_squares n _ lo hi

end Ordered
private theorem square_as_path (z : TreeZ) :
    ∃ k : TreeN, square (TreeQ.ofZ z : QStar) = square (natCast (K := QStar) k) := by
    cases TreeZ.nonNeg_or_neg_nonNeg z with
    | inl hp =>
        refine ⟨z.pos, ?_⟩
        have h := TreeZ.nonNeg_eq hp
        rw [TreeQ.natCast_eq_ofZ, ← h]
    | inr hn =>
        refine ⟨(-z).pos, ?_⟩
        have h := TreeZ.nonNeg_eq hn
        rw [TreeQ.natCast_eq_ofZ, ← h]
        unfold square
        have hz : (TreeQ.ofZ (-z) : QStar) * TreeQ.ofZ (-z) = TreeQ.ofZ z * TreeQ.ofZ z := by
            rw [← TreeQ.ofZ_mul, neg_mul_neg, TreeQ.ofZ_mul]
        exact hz.symm

theorem square_start_no_integer_square (a : TreeN) (h : TreeN.PathLT TreeN.one a)
    (z : TreeZ) : square (TreeQ.ofZ z : QStar) ≠ central (natCast (K := QStar) a) := by
    obtain ⟨k, hk⟩ := square_as_path z
    rw [hk]
    exact square_start_no_path_square a h k

theorem central_at_square {K : Type} [TOField K] (x : K) :
    central x = cube (square x) + -square x + 𝟙 := by
    let X : PE := PE.var TreeN.zero
    let O : PE := PE.one
    let C := X*X*X
    let P := X*X
    have hc : polyCheck (C*C + -P + O) (P*P*P + -P + O) = true := by decide +kernel
    exact polyCheck_sound (lookup [x]) hc

theorem square_arity_coefficient_no_integer_square (a : TreeN)
    (h : TreeN.PathLT TreeN.one a) (z : TreeZ) :
    square (TreeQ.ofZ z : QStar) ≠
      cube (natCast (K := QStar) (a*a)) + -natCast (K := QStar) (a*a) + 𝟙 := by
    rw [TOField.natCast_mul]
    change square (TreeQ.ofZ z : QStar) ≠
      cube (square (natCast (K := QStar) a)) + -square (natCast (K := QStar) a) + 𝟙
    rw [← central_at_square]
    exact square_start_no_integer_square a h z

theorem coefficient_factorization {K : Type} [TOField K] (p : K) :
    cube p + -p + 𝟙 = 𝟙 + (p + -𝟙)*p*(p+𝟙) := by
    let P : PE := PE.var TreeN.zero
    let O : PE := PE.one
    have hc : polyCheck (P*P*P + -P + O) (O+(P + -O)*P*(P+O)) = true := by decide +kernel
    exact polyCheck_sound (lookup [p]) hc

theorem successor_coefficient_delta {K : Type} [TOField K] (p : K) :
    (cube (p+𝟙) + -(p+𝟙) + 𝟙) + -(cube p + -p + 𝟙) = ((𝟙+𝟙)+𝟙)*p*(p+𝟙) := by
    let P : PE := PE.var TreeN.zero
    let O : PE := PE.one
    let Q := P+O
    have hc : polyCheck (Q*Q*Q + -Q + O + -(P*P*P + -P + O))
      (((O+O)+O)*P*(P+O)) = true := by decide +kernel
    exact polyCheck_sound (lookup [p]) hc

theorem one_boundary (K : Type) [TOField K] :
    central (𝟙 : K) = square (𝟙 : K) := by
    unfold central cube square
    rw [one_mul, one_mul, one_mul, add_neg_cancel, zero_add]

end LocalStar.Rootless.SuccessorSquareGap
