import Phase3_0271.D3AnglePairBase

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEWaiting.AngleDefect CNNA.PaperEWaiting.AngleStrict CNNA.PaperEWaiting.AnglePairBase
open CNNA.PaperEWaiting.ActualCode CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.AnglePair

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "num" => (TreeR.natR : TreeN→F)
local notation "four" => (((𝟙:F)+𝟙)+(𝟙+𝟙))
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def angleDiff (x y : Quad) : F := A x+ -A y
def Goal (x y : Quad) : Prop := angleDiff x y*angleDiff x y≤four*(defect x y+defect x y)

private theorem sq_inc {a b : F} (ha : 𝟘≤a) (h : a≤b) : a*a≤b*b := by
  have hb := TreeR.le_trans ha h
  have h1 := TreeR.mul_le_mul_of_nonneg_left ha h
  rw [mul_comm a b] at h1
  exact TreeR.le_trans h1 (TreeR.mul_le_mul_of_nonneg_left hb h)

private theorem pos_four : (𝟘:F)<four := by
  have h := TreeR.lt_trans TreeR.zero_lt_one (above TreeR.zero_lt_one)
  exact TreeR.lt_trans h (above h)

private theorem square_double (x : F) : (x+x)*(x+x)=four*(x*x) := by
  let X:=PE.var o
  let U:=PE.one
  exact polyCheck_sound (lookup [x]) (show polyCheck ((X+X)*(X+X)) (((U+U)+(U+U))*(X*X))=true from by decide +kernel)

private theorem defect_symm (x y : Quad) : defect x y=defect y x := by
  unfold defect scalar
  rw [mul_comm (eval x) (eval y),mul_comm (ordinate x) (ordinate y)]

private theorem diff_symm (x y : Quad) : angleDiff x y= -angleDiff y x := by unfold angleDiff; rw [neg_add,neg_neg,add_comm]

private theorem goal_symm (x y : Quad) (h : Goal y x) : Goal x y := by
  unfold Goal at h ⊢
  rw [diff_symm x y,neg_mul_neg,defect_symm x y]
  exact h

private theorem mixed (x y : Quad) (hx : Inside x) (hy : Inside y) (hxn : eval x≤𝟘) (hyp : 𝟘≤eval y) : Goal x y := by
  obtain ⟨h0,h⟩ := mixed_angle_bound x y hx hy hxn hyp
  have h1 := sq_inc h0 h
  rw [square_double] at h1
  have e : eval y+ -eval x = -(eval x+ -eval y) := by rw [neg_add,neg_neg,add_comm]
  rw [e,neg_mul_neg] at h1
  have h2 := TreeR.add_le_add_left ((eval x+ -eval y)*(eval x+ -eval y))
    (c109_mul_self_nonneg (ordinate x+ -ordinate y))
  rw [add_zero,chord x y hx hy] at h2
  unfold Goal angleDiff
  exact TreeR.le_trans h1 (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt pos_four) h2)

private theorem defect_upper (x y : Quad) (hx : Inside x) (hy : Inside y) (h : SameSide x y) :
    defect (T x) (T y)≤(defect x y+defect x y)+(defect x y+defect x y) := by
  have e : defect (T x) (T y)=(defect x y+defect x y)*(𝟙+scalar x y) := by
    rw [defect,double_dot x y hx hy h]
    let A:=PE.var o
    let U:=PE.one
    unfold defect
    exact polyCheck_sound (lookup [scalar x y]) (show polyCheck
      (U+ -(A*A+A*A+ -U)) (((U+ -A)+(U+ -A))*(U+A))=true from by decide +kernel)
  have hd:=defect_nonneg x y hx hy
  have hs : scalar x y≤𝟙 := by
    have z:=TreeR.add_le_add_right (scalar x y) hd
    unfold defect at z
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at z
  have hsum := TreeR.add_le_add hd hd
  rw [zero_add] at hsum
  have h1 := TreeR.add_le_add_left (𝟙:F) hs
  have h2 := TreeR.mul_le_mul_of_nonneg_left hsum h1
  rw [← e,left_distrib,mul_one] at h2
  exact h2

private theorem cancel_four {a b : F} (h : four*a≤four*b) : a≤b := by
  apply TreeR.le_of_not_lt
  intro hn
  exact TreeR.not_lt_of_le h (TreeR.mul_lt_mul_of_pos_left pos_four hn)

private theorem step_transfer (x y : Quad) (hx : Inside x) (hy : Inside y) (h : SameSide x y)
    (he : (angleDiff x y+angleDiff x y)*(angleDiff x y+angleDiff x y)=angleDiff (T x) (T y)*angleDiff (T x) (T y))
    (hT : Goal (T x) (T y)) : Goal x y := by
  unfold Goal at hT ⊢
  rw [square_double] at he
  have h1 := TreeR.add_le_add (defect_upper x y hx hy h) (defect_upper x y hx hy h)
  have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt pos_four) h1
  have e : four*(((defect x y+defect x y)+(defect x y+defect x y))+((defect x y+defect x y)+(defect x y+defect x y))) =
      four*(four*(defect x y+defect x y)) := by
    let D:=PE.var o
    let U:=PE.one
    let R:=(U+U)+(U+U)
    let A:=D+D
    exact polyCheck_sound (lookup [defect x y]) (show polyCheck (R*((A+A)+(A+A))) (R*(R*A))=true from by decide +kernel)
  rw [e] at hh
  rw [← he] at hT
  exact cancel_four (TreeR.le_trans hT hh)

private theorem double_pos_diff (x y : Quad) (hx : 𝟘≤eval x) (hy : 𝟘≤eval y) :
    angleDiff x y+angleDiff x y=angleDiff (T x) (T y) := by
  unfold angleDiff
  rw [positive x hx,positive y hy,← mul_neg,← left_distrib,← right_distrib,c109_half_double,one_mul]

private theorem double_neg_diff (x y : Quad) (hx : eval x<𝟘) (hy : eval y<𝟘) :
    angleDiff x y+angleDiff x y= -angleDiff (T x) (T y) := by
  unfold angleDiff
  rw [negative x hx,negative y hy]
  let U:=PE.var o
  let V:=PE.var (s o)
  let B:=PE.var (s (s o))
  let W:=PE.one
  have e := polyCheck_sound (lookup [A (T x),A (T y),H]) (show polyCheck
    (((W+ -(B*U))+ -(W+ -(B*V)))+((W+ -(B*U))+ -(W+ -(B*V))))
    ((B+B)*(-(U+ -V)))=true from by decide +kernel)
  change _=(H+H)*(-(A (T x)+ -A (T y))) at e
  rwa [c109_half_double,one_mul] at e

private theorem strictly_negative (x : Quad) (h : ¬𝟘≤eval x) : eval x<𝟘 := by
  letI := decidePos (qneg x)
  by_cases z : 𝟘<eval (qneg x)
  · rw [eval_neg] at z
    have t:=TreeR.add_lt_add_right (eval x) z
    rwa [zero_add,neg_add_cancel] at t
  · have t := TreeR.le_of_not_lt z
    rw [eval_neg] at t
    have t' := TreeR.neg_le_neg t
    rw [neg_zero,neg_neg] at t'
    exact False.elim (h t')

private theorem branches (x y : Quad) (hx : Inside x) (hy : Inside y) : Goal x y ∨
    (SameSide x y ∧ (Goal (T x) (T y)→Goal x y)) := by
  letI := decideNonneg x
  letI := decideNonneg y
  by_cases a : 𝟘≤eval x
  · by_cases b : 𝟘≤eval y
    · have h : SameSide x y := Or.inl ⟨a,b⟩
      right
      refine ⟨h,?_⟩
      intro t
      exact step_transfer x y hx hy h (by rw [double_pos_diff x y a b]) t
    · exact Or.inl (goal_symm x y (mixed y x hy hx (TreeR.le_of_lt (strictly_negative y b)) a))
  · have an := strictly_negative x a
    by_cases b : 𝟘≤eval y
    · exact Or.inl (mixed x y hx hy (TreeR.le_of_lt an) b)
    · have bn:=strictly_negative y b
      have h : SameSide x y := Or.inr ⟨TreeR.le_of_lt an,TreeR.le_of_lt bn⟩
      right
      refine ⟨h,?_⟩
      intro t
      exact step_transfer x y hx hy h (by rw [double_neg_diff x y an bn,neg_mul_neg]) t

private theorem count_ge (n : TreeN) (d : F) (hd : 𝟘≤d) : d≤num (s n)*d := by
  rw [next_num,right_distrib,one_mul]
  have h:=r84C_mul_nonneg (CNNA.PaperECompletion.num_nonneg n) hd
  have z:=TreeR.add_le_add_right d h
  rwa [zero_add] at z

private theorem goal_large (n : TreeN) (x y : Quad) (hx : Inside x) (hy : Inside y)
    (h : 𝟙<num (s n)*defect x y) : Goal x y := by
  induction n generalizing x y with
  | nil =>
    rcases branches x y hx hy with p|p
    · exact p
    · have h' := defect_le_one x y (dot_nonnegative x y p.1)
      change 𝟙<num TreeN.one*defect x y at h
      rw [TreeR.natR_one,one_mul] at h
      exact False.elim (TreeR.not_lt_of_le h' h)
  | cons i n ih =>
    cases i
    rcases branches x y hx hy with p|p
    · exact p
    · have hd:=defect_nonneg x y hx hy
      have hh:=defect_grow x y hx hy p.1
      have h1:=count_ge n (defect x y) hd
      have h2:=TreeR.add_le_add_left (num (s n)*defect x y) h1
      rw [← left_distrib] at h2
      have h3:=TreeR.mul_le_mul_of_nonneg_left (CNNA.PaperECompletion.num_nonneg (s n)) hh
      change 𝟙<num (s (s n))*defect x y at h
      rw [next_num,right_distrib,one_mul] at h
      exact p.2 (ih _ _ (inside_T x hx) (inside_T y hy) (TreeR.lt_of_lt_of_le h (TreeR.le_trans h2 h3)))

theorem angle_chord_bound (x y : Quad) (hx : Inside x) (hy : Inside y) : Goal x y := by
  have key (a b : Quad) (ha : Inside a) (hb : Inside b) (h : eval a<eval b) : Goal a b := by
    have hp:=defect_pos a b ha hb h
    obtain ⟨n,hn⟩ := absorb hp ((𝟙:F)+𝟙)
    exact goal_large n a b ha hb (TreeR.lt_of_lt_of_le (above TreeR.zero_lt_one) (hn (s n) (TreeN.le_succ n)))
  letI := decideLt x y
  letI := decideLt y x
  by_cases h : eval x<eval y
  · exact key x y hx hy h
  · by_cases h' : eval y<eval x
    · exact goal_symm x y (key y x hy hx h')
    · have e := TreeR.le_antisymm (TreeR.le_of_not_lt h') (TreeR.le_of_not_lt h)
      have q := CNNA.PaperEAngle.same x y e
      unfold Goal angleDiff
      rw [q,add_neg_cancel,zero_mul]
      have d := defect_nonneg x y hx hy
      have h := TreeR.add_le_add d d
      rw [zero_add] at h
      exact r84C_mul_nonneg (TreeR.le_of_lt pos_four) h

end CNNA.PaperEWaiting.AnglePair
