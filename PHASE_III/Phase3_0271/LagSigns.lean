import Phase3_0267.SeedInvariant

/-!
For the native binary port put b_n = Im z_n / √7.  The strict high cut of the
cumulative discrepancy is exactly b_n b_{n+1} > 0.  Away from b_0 this defines
a rotation code whose return gaps are four and five.  No angular parametrisation
or numerical tests of the trajectory enter the proof.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant

namespace CNNA.PaperELagCoding

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "q" => quarterQ
local notation "t" => ((𝟙 : QStar)+halfQ)


def ordinate (n : TreeN) := (phaseOrbit n).2
local notation "b" => ordinate

def cut (n : TreeN) : Bool := @decide (𝟘 < b n * b (s n)) (TOField.decLT _ _)

theorem cut_iff (n : TreeN) : cut n = true ↔ 𝟘 < b n * b (s n) := by
  letI := TOField.decLT (𝟘 : QStar) (b n * b (s n))
  exact decide_eq_true_iff

private theorem recursion_poly (a y c d w : QStar) :
    d*(c*a + -(d*w*y)) + c*(d*a+c*y) =
      -((c*c+d*d*w)*y)+(c+c)*(d*a+c*y) := by
  let A := PE.var o
  let B := PE.var (s o)
  let C := PE.var (s (s o))
  let D := PE.var (s (s (s o)))
  let W := PE.var (s (s (s (s o))))
  exact polyCheck_sound (lookup [a,y,c,d,w]) (show polyCheck
    (D*(C*A + -(D*W*B)) + C*(D*A+C*B))
    (-((C*C+D*D*W)*B)+(C+C)*(D*A+C*B)) = true from by decide +kernel)

theorem ordinate_next (n : TreeN) :
    b (s (s n)) = -(b n + t * b (s n)) := by
  let a := (phaseOrbit n).1
  let y := (phaseOrbit n).2
  change q*(phaseC*a + -(q*r162SevenQ*y)) + phaseC*(q*a + phaseC*y) =
    -(y + t * (q*a + phaseC*y))
  have hc : phaseC + phaseC = -t :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  rw [recursion_poly,phase_coeff_norm,one_mul,hc,neg_mul,neg_add]

private theorem recurrence3 (n : TreeN) :
    b (s (s (s n))) = t*b n + (𝟙+q)*b (s n) := by
  have he : t*t = 𝟙+(𝟙+q) :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  rw [ordinate_next (s n),ordinate_next n,mul_neg,left_distrib,← mul_assoc,he,
    right_distrib 𝟙 (𝟙+q),one_mul,neg_add (b (s n)),neg_neg,add_left_comm,← add_assoc (-(b (s n))),neg_add_cancel,zero_add]

private theorem recurrence4 (n : TreeN) :
    b (s (s (s (s n)))) = -((𝟙+q)*b n + threeQuarterQ*b (s n) * halfQ) := by
  have he : t*(𝟙+q) = t + halfQ*threeQuarterQ :=
    of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
  rw [recurrence3 (s n),ordinate_next n,mul_neg,left_distrib,← mul_assoc,mul_comm (𝟙+q) t,
    he,right_distrib t,neg_add,neg_add,add_left_comm,← add_assoc (t*b (s n)),add_neg_cancel,zero_add,
    mul_assoc,mul_comm halfQ,← neg_add]

private theorem extreme (n : TreeN) :
    b n + -b (s (s (s (s (s n))))) = q*(b (s (s (s n))) + -b (s (s n))) := by
  have hh (k : TreeN) : b k = -(b (s (s k)) + t*b (s k)) := by
    rw [ordinate_next,neg_add,neg_neg,add_assoc,add_neg_cancel,add_zero]
  have rev (k : TreeN) : b k = t*b (s (s (s k))) + (𝟙+q)*b (s (s k)) := by
    have he : t*t = 𝟙+(𝟙+q) :=
      of_decide_eq_true (inst := decEqK _ _) (by decide +kernel)
    rw [hh k,hh (s k),mul_neg,left_distrib,← mul_assoc,he,right_distrib 𝟙 (𝟙+q),one_mul,
      neg_add (b (s (s k))),neg_neg,add_left_comm,← add_assoc (-(b (s (s k)))),neg_add_cancel,zero_add]
  have he : t = (𝟙+q)+q := by rw [add_assoc,quarter_double]
  rw [rev n,recurrence3 (s (s n)),he]
  let X := PE.var o
  let Y := PE.var (s o)
  let A := PE.var (s (s o))
  let D := PE.var (s (s (s o)))
  exact polyCheck_sound (lookup [b (s (s n)),b (s (s (s n))),𝟙+q,q]) (show polyCheck
    (((A+D)*Y+A*X)+ -((A+D)*X+A*Y)) (D*(Y+ -X)) = true from by decide +kernel)

private theorem pos_sum {x y : QStar} (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y :=
  TOField.lt_trans hx (TOField.lt_add_of_pos_right hy)

private theorem opp {x : QStar} (hx : 𝟘 < x) : -x < 𝟘 := by
  have he := TOField.neg_lt_neg hx
  rwa [neg_zero] at he

private theorem opp' {x : QStar} (hx : x < 𝟘) : 𝟘 < -x := by
  have he := TOField.neg_lt_neg hx
  rwa [neg_zero] at he

private theorem nn {x y : QStar} (hx : x < 𝟘) (hy : y < 𝟘) : 𝟘 < x*y := by
  have he := TOField.mul_pos (opp' hx) (opp' hy)
  rwa [neg_mul,mul_neg,neg_neg] at he

private theorem pn {x y : QStar} (hx : 𝟘 < x) (hy : y < 𝟘) : ¬ 𝟘 < x*y := by
  have he := opp (TOField.mul_pos hx (opp' hy))
  rw [mul_neg,neg_neg] at he
  exact TOField.not_lt_of_le (TOField.le_of_lt he)

private theorem np {x y : QStar} (hx : x < 𝟘) (hy : 𝟘 < y) : ¬ 𝟘 < x*y := by
  rw [mul_comm]
  exact pn hy hx

private theorem signs {x : QStar} (hx : x ≠ 𝟘) : 𝟘 < x ∨ x < 𝟘 := by
  rcases TOField.lt_or_le 𝟘 x with h|h
  · exact Or.inl h
  · exact Or.inr (TOField.lt_of_le_of_ne h hx)

private theorem orient {x y : QStar} (h : 𝟘 < x*y) :
    (𝟘 < x ∧ 𝟘 < y) ∨ (x < 𝟘 ∧ y < 𝟘) := by
  have hx : x ≠ 𝟘 := by
    intro he
    rw [he,zero_mul] at h
    exact TOField.lt_irrefl _ h
  have hy : y ≠ 𝟘 := by
    intro he
    rw [he,mul_zero] at h
    exact TOField.lt_irrefl _ h
  rcases signs hx with a|a <;> rcases signs hy with c|c
  · exact Or.inl ⟨a,c⟩
  · exact False.elim (pn a c h)
  · exact False.elim (np a c h)
  · exact Or.inr ⟨a,c⟩

private theorem neg_sum {x y : QStar} (hx : x < 𝟘) (hy : y < 𝟘) : x+y < 𝟘 := by
  have he := opp (pos_sum (opp' hx) (opp' hy))
  rwa [← neg_add,neg_neg] at he

private theorem pn' {x y : QStar} (hx : 𝟘 < x) (hy : y < 𝟘) : x*y < 𝟘 := by
  have he := opp (TOField.mul_pos hx (opp' hy))
  rwa [mul_neg,neg_neg] at he

private theorem half_pos' : (𝟘 : QStar) < halfQ := ff_ew_half_facts.2.1

theorem cut_spacing (n : TreeN) (hn : cut n = true) :
    cut (s n) = false ∧ cut (s (s n)) = false ∧ cut (s (s (s n))) = false := by
  have ht := pos_sum TOField.zero_lt_one half_pos'
  have hu := pos_sum TOField.zero_lt_one quarter_pos
  have hf (k : TreeN) (h : ¬ 𝟘 < b k * b (s k)) : cut k = false :=
    Bool.eq_false_iff.mpr (fun e => h ((cut_iff _).mp e))
  rcases orient ((cut_iff _).mp hn) with ⟨x,y⟩|⟨x,y⟩
  · have c : b (s (s n)) < 𝟘 := by
      rw [ordinate_next]
      exact opp (pos_sum x (TOField.mul_pos ht y))
    have d : 𝟘 < b (s (s (s n))) := by
      rw [recurrence3]
      exact pos_sum (TOField.mul_pos ht x) (TOField.mul_pos hu y)
    have e : b (s (s (s (s n)))) < 𝟘 := by
      rw [recurrence4,mul_comm _ halfQ]
      exact opp (pos_sum (TOField.mul_pos hu x)
        (TOField.mul_pos half_pos' (TOField.mul_pos threeQuarter_pos y)))
    exact ⟨hf _ (pn y c),hf _ (np c d),hf _ (pn d e)⟩
  · have c : 𝟘 < b (s (s n)) := by
      rw [ordinate_next]
      exact opp' (neg_sum x (pn' ht y))
    have d : b (s (s (s n))) < 𝟘 := by
      rw [recurrence3]
      exact neg_sum (pn' ht x) (pn' hu y)
    have e : 𝟘 < b (s (s (s (s n)))) := by
      rw [recurrence4,mul_comm _ halfQ]
      exact opp' (neg_sum (pn' hu x) (pn' half_pos' (pn' threeQuarter_pos y)))
    exact ⟨hf _ (np y c),hf _ (pn c d),hf _ (np d e)⟩

private theorem flip_lt (j : Child (r248Arity o)) {n : TreeN} (h : cut n = false)
    (hx : 𝟘 < b n) : b (s n) < 𝟘 := by
  rcases signs (second_ne j n) with hy|hy
  · exact False.elim (Bool.eq_false_iff.mp h ((cut_iff n).mpr (TOField.mul_pos hx hy)))
  · exact hy

private theorem flip_gt (j : Child (r248Arity o)) {n : TreeN} (h : cut n = false)
    (hx : b n < 𝟘) : 𝟘 < b (s n) := by
  rcases signs (second_ne j n) with hy|hy
  · exact hy
  · exact False.elim (Bool.eq_false_iff.mp h ((cut_iff n).mpr (nn hx hy)))

theorem cut_return (j : Child (r248Arity o)) (k : TreeN)
    (h₀ : cut (s k) = false) (h₁ : cut (s (s k)) = false)
    (h₂ : cut (s (s (s k))) = false) (h₃ : cut (s (s (s (s k)))) = false) :
    cut (s (s (s (s (s k))))) = true := by
  apply Decidable.byContradiction
  intro hn
  have h₄ := Bool.eq_false_iff.mpr hn
  have he := extreme (s k)
  rcases signs (show b (s k) ≠ 𝟘 from second_ne j k) with a|a
  · have c := flip_gt j h₁ (flip_lt j h₀ a)
    have d := flip_lt j h₂ c
    have e := flip_lt j h₄ (flip_gt j h₃ d)
    have hh := pos_sum a (opp' e)
    rw [he] at hh
    exact TOField.lt_irrefl _ (TOField.lt_trans hh (pn' quarter_pos (neg_sum d (opp c))))
  · have c := flip_lt j h₁ (flip_gt j h₀ a)
    have d := flip_gt j h₂ c
    have e := flip_gt j h₄ (flip_lt j h₃ d)
    have hh := neg_sum a (opp e)
    rw [he] at hh
    exact TOField.lt_irrefl _ (TOField.lt_trans (TOField.mul_pos quarter_pos (pos_sum d (opp' c))) hh)

end CNNA.PaperELagCoding
