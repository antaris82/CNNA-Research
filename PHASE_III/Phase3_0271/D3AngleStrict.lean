import Phase3_0271.D3AngleDefect

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEWaiting.AngleDefect CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.AngleStrict

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "num" => (TreeR.natR : TreeN → F)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private theorem reverse_lt {a b : F} (h : a < b) : -b < -a := by
  have t := TreeR.add_lt_add_right (-b) h
  rw [add_neg_cancel] at t
  have z := TreeR.add_lt_add_right (-a) t
  rwa [add_right_comm,add_neg_cancel,zero_add,zero_add] at z

private theorem negative_of_not_nonneg (x : Quad) (h : ¬ 𝟘 ≤ eval x) : eval x < 𝟘 := by
  have hn := TreeR.neg_le_neg (TreeR.le_of_not_lt (fun e => h (TreeR.le_of_lt e)))
  rw [neg_zero,← eval_neg] at hn
  have hp := eval_strict_pos (qneg x) hn (by
    intro he
    have hh := congrArg Neg.neg he
    rw [eval_neg,neg_neg,neg_zero] at hh
    exact h (by rw [hh]; exact TreeR.le_refl _))
  rw [eval_neg] at hp
  have ht := TreeR.add_lt_add_right (eval x) hp
  rwa [zero_add,neg_add_cancel] at ht

private theorem nonnegative_angle (x : Quad) (h : 𝟘 ≤ eval x) : A x ≤ H := by
  rw [positive x h]
  have ht := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (CNNA.PaperEAngle.range (T x)).2
  rwa [mul_one] at ht

private theorem negative_angle (x : Quad) (h : eval x < 𝟘) : H < A x := by
  have hn := reverse_lt h
  rw [neg_zero] at hn
  have hs := TreeR.mul_pos hn hn
  rw [neg_mul_neg] at hs
  have hg : -(𝟙:F) < eval (T x) := by
    rw [eval_T]
    have t := TreeR.lt_trans hs (above hs)
    have v := TreeR.add_lt_add_right (-(𝟙:F)) t
    rwa [zero_add] at v
  have ha := cosine.lt (T x) hg
  have hp := TreeR.mul_lt_mul_of_pos_left c109_half_pos ha
  rw [mul_one] at hp
  have h' := reverse_lt hp
  have z := TreeR.add_lt_add_right 𝟙 h'
  have e : (𝟙:F)+ -H=H := by
    calc
      (𝟙:F)+ -H=(H+H)+ -H := congrArg (fun v : F => v+ -H) c109_half_double.symm
      _=H := by rw [add_assoc,add_neg_cancel,add_zero]
  rw [add_comm (-H) 𝟙,e,add_comm (-(H*A (T x))) 𝟙,← negative x h] at z
  exact z

def SameSide (x y : Quad) := (𝟘 ≤ eval x ∧ 𝟘 ≤ eval y) ∨ (eval x ≤ 𝟘 ∧ eval y ≤ 𝟘)

theorem branch (x y : Quad) : RApart (A x) (A y) ∨
    (SameSide x y ∧ (RApart (A (T x)) (A (T y)) → RApart (A x) (A y))) := by
  letI := decideNonneg x
  letI := decideNonneg y
  by_cases hx : 𝟘 ≤ eval x
  · by_cases hy : 𝟘 ≤ eval y
    · right; refine ⟨Or.inl ⟨hx,hy⟩,?_⟩
      intro h
      rw [positive x hx,positive y hy]
      rcases h with a|a
      · exact Or.inl (TreeR.mul_lt_mul_of_pos_left c109_half_pos a)
      · exact Or.inr (TreeR.mul_lt_mul_of_pos_left c109_half_pos a)
    · left; exact Or.inl (TreeR.lt_of_le_of_lt (nonnegative_angle x hx) (negative_angle y (negative_of_not_nonneg y hy)))
  · have hx' := negative_of_not_nonneg x hx
    by_cases hy : 𝟘 ≤ eval y
    · left; exact Or.inr (TreeR.lt_of_le_of_lt (nonnegative_angle y hy) (negative_angle x hx'))
    · have hy' := negative_of_not_nonneg y hy
      right; refine ⟨Or.inr ⟨TreeR.le_of_lt hx',TreeR.le_of_lt hy'⟩,?_⟩
      intro h
      rw [negative x hx',negative y hy']
      rcases h with a|a
      · right
        have t := TreeR.add_lt_add_right 𝟙 (reverse_lt (TreeR.mul_lt_mul_of_pos_left c109_half_pos a))
        rwa [add_comm (-(H*A (T y))) 𝟙,add_comm (-(H*A (T x))) 𝟙] at t
      · left
        have t := TreeR.add_lt_add_right 𝟙 (reverse_lt (TreeR.mul_lt_mul_of_pos_left c109_half_pos a))
        rwa [add_comm (-(H*A (T x))) 𝟙,add_comm (-(H*A (T y))) 𝟙] at t

private theorem count_ge (n : TreeN) (d : F) (hd : 𝟘 ≤ d) : d ≤ num (s n)*d := by
  rw [next_num,right_distrib,one_mul]
  have h := r84C_mul_nonneg (CNNA.PaperECompletion.num_nonneg n) hd
  have z := TreeR.add_le_add_right d h
  rwa [zero_add] at z

theorem apart_large (n : TreeN) (x y : Quad) (hx : Inside x) (hy : Inside y)
    (h : 𝟙 < num (s n)*defect x y) : RApart (A x) (A y) := by
  induction n generalizing x y with
  | nil =>
    rcases branch x y with p|p
    · exact p
    · have h' := defect_le_one x y (dot_nonnegative x y p.1)
      change 𝟙 < num TreeN.one*defect x y at h
      rw [TreeR.natR_one,one_mul] at h
      exact False.elim (TreeR.not_lt_of_le h' h)
  | cons a n ih =>
    cases a
    rcases branch x y with p|p
    · exact p
    · have hd := defect_nonneg x y hx hy
      have hh := defect_grow x y hx hy p.1
      have h1 := count_ge n (defect x y) hd
      have h2 := TreeR.add_le_add_left (num (s n)*defect x y) h1
      rw [← left_distrib] at h2
      have h3 := TreeR.mul_le_mul_of_nonneg_left (CNNA.PaperECompletion.num_nonneg (s n)) hh
      change 𝟙 < num (s (s n))*defect x y at h
      rw [next_num,right_distrib,one_mul] at h
      exact p.2 (ih _ _ (inside_T x hx) (inside_T y hy) (TreeR.lt_of_lt_of_le h (TreeR.le_trans h2 h3)))

theorem strict_antitone (x y : Quad) (hx : Inside x) (hy : Inside y) (h : eval x < eval y) : A y < A x := by
  have hp := defect_pos x y hx hy h
  obtain ⟨n,hn⟩ := absorb hp ((𝟙:F)+𝟙)
  have hu : (𝟙:F) < 𝟙+𝟙 := above TreeR.zero_lt_one
  have hu' := TreeR.lt_of_lt_of_le hu (hn (s n) (TreeN.le_succ n))
  rcases apart_large n x y hx hy hu' with t|t
  · exact False.elim (TreeR.not_lt_of_le (antitone x y (TreeR.le_of_lt h)) t)
  · exact t

end CNNA.PaperEWaiting.AngleStrict
