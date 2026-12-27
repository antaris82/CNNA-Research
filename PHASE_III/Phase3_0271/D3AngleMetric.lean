import Phase3_0271.D3ArcIntervals

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperEAngle CNNA.PaperELag
open CNNA.PaperEWaiting.AngleDefect CNNA.PaperEWaiting.AngleStrict CNNA.PaperEWaiting.ActualCode
open CNNA.PaperEPrototype.ReturnStep CNNA.PaperERegeneration

namespace CNNA.PaperEWaiting.AngleMetric

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def gap (x : Quad) : F := 𝟙+ -eval x
def weight (x : Quad) : F := ordinate x*(𝟙+(gap x+gap x))
local notation "q" => (ofQ threeQuarterQ : F)
local notation "three" => ((𝟙:F)+𝟙+𝟙)
local notation "four" => (((𝟙:F)+𝟙)+(𝟙+𝟙))

private theorem gap_nonnegative (x : Quad) (h : eval x≤𝟙) : 𝟘≤gap x := gap_nonneg h
private theorem gap_le_one (x : Quad) (h : 𝟘≤eval x) : gap x≤𝟙 := by
  have t := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg h)
  rwa [neg_zero,add_zero] at t

theorem gap_step (x : Quad) : gap (T x)=(gap x+gap x)*(𝟙+eval x) := by
  unfold gap
  rw [eval_T]
  let X:=PE.var o
  let U:=PE.one
  exact polyCheck_sound (lookup [eval x]) (show polyCheck
    (U+ -(X*X+X*X+ -U)) (((U+ -X)+(U+ -X))*(U+X))=true from by decide +kernel)

theorem gap_grow (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x) : gap x+gap x≤gap (T x) := by
  have h := TreeR.add_le_add (gap_nonnegative x hx.2) (gap_nonnegative x hx.2)
  rw [zero_add] at h
  have h1:=TreeR.add_le_add_left (𝟙:F) hp
  rw [add_zero] at h1
  have e:=TreeR.mul_le_mul_of_nonneg_left h h1
  rwa [mul_one,← gap_step] at e

private theorem q_square : q*q = H+ofQ quarterQ*ofQ quarterQ := by
  have e : q=ofQ quarterQ+H := by rw [threeQuarterQ,ofQ_add,halfR_agree]
  have hh : H*H=ofQ quarterQ := by rw [← halfR_agree,← ofQ_mul,CNNA.PaperEWaiting.Crossing.half_square]
  have hq : ofQ quarterQ+ofQ quarterQ=H := by rw [← ofQ_add,quarter_double,halfR_agree]
  let X:=PE.var o
  let Y:=PE.var (s o)
  have ep := polyCheck_sound (lookup [ofQ quarterQ,H]) (show polyCheck
    ((X+Y)*(X+Y)) (X*X+(X*Y+X*Y)+Y*Y)=true from by decide +kernel)
  change (ofQ quarterQ+H)*(ofQ quarterQ+H)=ofQ quarterQ*ofQ quarterQ+(ofQ quarterQ*H+ofQ quarterQ*H)+H*H at ep
  rw [← left_distrib,c109_half_double,mul_one,hh,add_assoc,hq,add_comm (ofQ quarterQ*ofQ quarterQ) H] at ep
  rw [e]
  exact ep

private theorem step_nonneg (x : Quad) (hp : q≤eval x) : 𝟘≤eval (T x) := by
  have hq : 𝟘 < q := by
    have h := ofQ_lt_ofQ threeQuarter_pos
    rwa [ofQ_zero] at h
  have h1 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hq) hp
  rw [mul_comm q (eval x)] at h1
  have h2 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans (TreeR.le_of_lt hq) hp) hp
  have hs := TreeR.le_trans h1 h2
  rw [q_square] at hs
  have hsq := TreeR.add_le_add_left H (c109_mul_self_nonneg (ofQ quarterQ))
  rw [add_zero] at hsq
  have hh := TreeR.le_trans hsq hs
  have h := TreeR.add_le_add hh hh
  rw [c109_half_double] at h
  have h' := TreeR.add_le_add_right (-(𝟙:F)) h
  rwa [add_neg_cancel,← eval_T] at h'

private theorem ord_le_one (x : Quad) (hx : Inside x) : ordinate x≤𝟙 := by
  apply r67C_le_of_sq_le _ 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one)
  rw [ord_square x hx,mul_one]
  have z:=TreeR.add_le_add_left (𝟙:F) (TreeR.neg_le_neg (c109_mul_self_nonneg (eval x)))
  rwa [neg_zero,add_zero] at z

private theorem middle_sine (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x) (hq : eval x≤q) : H≤ordinate x := by
  have h1:=TreeR.mul_le_mul_of_nonneg_left hp hx.2
  rw [mul_one] at h1
  have hs := TreeR.le_trans h1 hq
  have t:=TreeR.add_le_add_left (𝟙:F) (TreeR.neg_le_neg hs)
  apply r67C_le_of_sq_le H (ordinate x) (ord_nonneg x)
  rw [ord_square x hx,← halfR_agree,← ofQ_mul,CNNA.PaperEWaiting.Crossing.half_square]
  have e : (𝟙:F)+ -q=ofQ quarterQ := by
    rw [← ofQ_one,← ofQ_neg,← ofQ_add]
    apply congrArg ofQ
    rw [← quarter_complement,add_assoc,add_neg_cancel,add_zero]
  rwa [e] at t

private theorem lower_angle_base (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x) (hq : eval x≤q) : A x≤ordinate x+ordinate x := by
  have h:=TreeR.add_le_add (middle_sine x hx hp hq) (middle_sine x hx hp hq)
  rw [c109_half_double] at h
  exact TreeR.le_trans (CNNA.PaperEAngle.range x).2 h

private theorem count_ge (n : TreeN) (d : F) (hd : 𝟘≤d) : d≤num (s n)*d := by
  rw [next_num,right_distrib,one_mul]
  have h:=r84C_mul_nonneg (CNNA.PaperECompletion.num_nonneg n) hd
  have z:=TreeR.add_le_add_right d h
  rwa [zero_add] at z

private theorem horizon_step (n : TreeN) (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x)
    (h : 𝟙<num (s (s n))*gap x) : 𝟙<num (s n)*gap (T x) := by
  have hd:=gap_nonnegative x hx.2
  have hg:=gap_grow x hx hp
  have h1:=count_ge n (gap x) hd
  have h2:=TreeR.add_le_add_left (num (s n)*gap x) h1
  rw [← left_distrib] at h2
  have h3:=TreeR.mul_le_mul_of_nonneg_left (CNNA.PaperECompletion.num_nonneg (s n)) hg
  rw [next_num,right_distrib,one_mul] at h
  exact TreeR.lt_of_lt_of_le h (TreeR.le_trans h2 h3)

private theorem lower_angle_large (n : TreeN) (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x)
    (h : 𝟙<num (s n)*gap x) : A x≤ordinate x+ordinate x := by
  induction n generalizing x with
  | nil =>
    change 𝟙<num TreeN.one*gap x at h
    rw [TreeR.natR_one,one_mul] at h
    exact False.elim (TreeR.not_lt_of_le (gap_le_one x hp) h)
  | cons c n ih =>
    cases c
    letI := decideLt (qconst threeQuarterQ) x
    by_cases ht : eval (qconst threeQuarterQ)<eval x
    · have hq : q<eval x := by rw [eval_const] at ht; exact ht
      have hN := horizon_step n x hx hp h
      have hT := ih (T x) (inside_T x hx) (step_nonneg x (TreeR.le_of_lt hq)) hN
      have w := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hT
      rw [← positive x hp,left_distrib,half_split,ord_double_pos x hx hp] at w
      have he := TreeR.mul_le_mul_of_nonneg_left (ord_nonneg x) hx.2
      rw [mul_comm (ordinate x) (eval x),mul_one] at he
      have ee := TreeR.add_le_add he he
      rw [right_distrib] at w
      exact TreeR.le_trans w ee
    · have hq : eval x≤q := by
        apply TreeR.le_of_not_lt
        intro z
        exact ht (by rw [eval_const]; exact z)
      exact lower_angle_base x hx hp hq

private theorem gap_cases (x : Quad) (hx : Inside x) : eval x=𝟙 ∨ 𝟘<gap x := by
  letI := decideLt x (qconst 𝟙)
  by_cases h : eval x<eval (qconst 𝟙)
  · rw [eval_const,ofQ_one] at h
    exact Or.inr (CNNA.PaperELag.gap_pos h)
  · have e : 𝟙≤eval x := TreeR.le_of_not_lt (fun z => h (by rw [eval_const,ofQ_one]; exact z))
    exact Or.inl (TreeR.le_antisymm hx.2 e)

theorem angle_le_double_sine (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x) : A x≤ordinate x+ordinate x := by
  rcases gap_cases x hx with eq|hg
  · rw [at_one x eq]
    have h := TreeR.add_le_add (ord_nonneg x) (ord_nonneg x)
    rwa [zero_add] at h
  · obtain ⟨n,hn⟩ := absorb hg ((𝟙:F)+𝟙)
    exact lower_angle_large n x hx hp (TreeR.lt_of_lt_of_le (above TreeR.zero_lt_one) (hn (s n) (TreeN.le_succ n)))

private theorem quarter_gap_bound (x : Quad) (h : q≤eval x) : gap x≤ofQ quarterQ := by
  have e : (𝟙:F)+ -q=ofQ quarterQ := by
    rw [← ofQ_one,← ofQ_neg,← ofQ_add]
    apply congrArg ofQ
    rw [← quarter_complement,add_assoc,add_neg_cancel,add_zero]
  have hh := TreeR.add_le_add_left 𝟙 (TreeR.neg_le_neg h)
  rwa [e] at hh

private theorem poly_weight (x : Quad) (hx : Inside x) (h : q≤eval x) :
    𝟙+(gap x+gap x) ≤ eval x*(𝟙+(gap (T x)+gap (T x))) := by
  let d:=gap x
  have hd:=gap_nonnegative x hx.2
  have hd4 := TreeR.add_le_add (quarter_gap_bound x h) (quarter_gap_bound x h)
  rw [← ofQ_add,quarter_double,halfR_agree] at hd4
  have hd4' := TreeR.add_le_add hd4 hd4
  rw [c109_half_double] at hd4'
  have hd3 : d+d+d≤𝟙 := by
    have hh := TreeR.add_le_add_left (d+d+d) hd
    rw [add_zero,add_assoc (d+d)] at hh
    exact TreeR.le_trans hh hd4'
  have ha := gap_nonneg hd3
  have h2 := TreeR.add_le_add ha (c109_mul_self_nonneg d)
  rw [zero_add] at h2
  have h3 : 𝟘≤four*(𝟙+ -(d+d+d)+d*d) := by
    have hh := TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar))
    have htwo := TreeR.add_le_add hh hh
    rw [zero_add] at htwo
    have hfour := TreeR.add_le_add htwo htwo
    rw [zero_add] at hfour
    exact r84C_mul_nonneg hfour h2
  have h4 := TreeR.add_le_add_left (𝟙:F) h3
  rw [add_zero] at h4
  have h5 := r84C_mul_nonneg hd (TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) h4)
  have e0 : eval x=𝟙+ -d := by
    unfold d gap
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  have e : eval x*(𝟙+(gap (T x)+gap (T x))) + -(𝟙+(d+d)) =
      d*(𝟙+four*(𝟙+ -(d+d+d)+d*d)) := by
    rw [gap_step,e0]
    -- gap x in the recurrence is d; keep it opaque in the certificate.
    let D:=PE.var o
    let U:=PE.one
    let W:=(U+U)+(U+U)
    let A:=(D+D)*(U+(U+ -D))
    exact polyCheck_sound (lookup [d]) (show polyCheck
      ((U+ -D)*(U+(A+A))+ -(U+(D+D))) (D*(U+W*(U+ -(D+D+D)+D*D)))=true from by decide +kernel)
  rw [← e] at h5
  have z:=TreeR.add_le_add_right (𝟙+(d+d)) h5
  rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at z

private theorem weight_step (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x) (h : q≤eval x) :
    weight x≤H*weight (T x) := by
  have z:=TreeR.mul_le_mul_of_nonneg_left (ord_nonneg x) (poly_weight x hx h)
  have he : H*(eval x+eval x)=eval x := by rw [left_distrib,half_split]
  unfold weight
  rw [ord_double_pos x hx hp,← mul_assoc H,← mul_assoc H,he,mul_comm (eval x) (ordinate x),mul_assoc]
  exact z

private theorem weight_ge_sine (x : Quad) (hx : Inside x) : ordinate x≤weight x := by
  have h := gap_nonnegative x hx.2
  have hh := TreeR.add_le_add h h
  rw [zero_add] at hh
  have h1 := TreeR.add_le_add_left (𝟙:F) hh
  rw [add_zero] at h1
  have z := TreeR.mul_le_mul_of_nonneg_left (ord_nonneg x) h1
  rwa [mul_one] at z

private theorem weight_le_three (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x) : weight x≤three := by
  have ha:=gap_le_one x hp
  have hh:=TreeR.add_le_add_left (𝟙:F) (TreeR.add_le_add ha ha)
  have hnon := gap_nonnegative x hx.2
  have z:=TreeR.mul_le_mul_of_nonneg_left (ord_nonneg x) hh
  have hthree : 𝟘≤(𝟙:F)+(𝟙+𝟙) := by
    have h:=TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar))
    have t:=TreeR.add_le_add h (TreeR.add_le_add h h)
    rwa [zero_add,zero_add] at t
  have z' := TreeR.mul_le_mul_of_nonneg_left hthree (ord_le_one x hx)
  rw [mul_comm ((𝟙:F)+(𝟙+𝟙)) (ordinate x),mul_one,← add_assoc] at z'
  exact TreeR.le_trans z z'

private theorem weighted_base (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x) (hq : eval x≤q)
    (C : F) (hC : 𝟘<C) (hbind : C*A (qconst threeQuarterQ)=three) : weight x≤C*A x := by
  have h := antitone x (qconst threeQuarterQ) (by rw [eval_const]; exact hq)
  have z := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hC) h
  rw [hbind] at z
  exact TreeR.le_trans (weight_le_three x hx hp) z

private theorem weighted_large (n : TreeN) (x : Quad) (hx : Inside x) (hp : 𝟘≤eval x)
    (h : 𝟙<num (s n)*gap x) (C : F) (hC : 𝟘<C) (hbind : C*A (qconst threeQuarterQ)=three) : weight x≤C*A x := by
  induction n generalizing x with
  | nil =>
    change 𝟙<num TreeN.one*gap x at h
    rw [TreeR.natR_one,one_mul] at h
    exact False.elim (TreeR.not_lt_of_le (gap_le_one x hp) h)
  | cons c n ih =>
    cases c
    letI := decideLt (qconst threeQuarterQ) x
    by_cases ht : eval (qconst threeQuarterQ)<eval x
    · have hq : q<eval x := by rw [eval_const] at ht; exact ht
      have hN := horizon_step n x hx hp h
      have hT := ih (T x) (inside_T x hx) (step_nonneg x (TreeR.le_of_lt hq)) hN
      have w:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hT
      rw [mul_left_comm H C,← positive x hp] at w
      exact TreeR.le_trans (weight_step x hx hp (TreeR.le_of_lt hq)) w
    · have hq : eval x≤q := by
        apply TreeR.le_of_not_lt
        intro z
        exact ht (by rw [eval_const]; exact z)
      exact weighted_base x hx hp hq C hC hbind

theorem sine_angle_bound : ∃ C : F, 𝟘<C ∧ ∀ x : Quad, Inside x → 𝟘≤eval x →
    A x≤ordinate x+ordinate x ∧ ordinate x≤C*A x := by
  have hq : eval (qconst threeQuarterQ)<𝟙 := by
    rw [eval_const,← ofQ_one]
    exact ofQ_lt_ofQ threeQuarter_lt_one
  have ha := cosine.pos (qconst threeQuarterQ) hq
  obtain ⟨u,hu⟩ := TreeR.exists_inv_of_apart (Or.inr ha : RApart (A (qconst threeQuarterQ)) 𝟘)
  have hup : 𝟘<u := c109_pos_of_mul_pos ha (by rw [mul_comm,hu]; exact TreeR.zero_lt_one)
  let C:=three*u
  have hthree : 𝟘<three := TreeR.lt_trans (TreeR.lt_trans TreeR.zero_lt_one (above TreeR.zero_lt_one)) (above TreeR.zero_lt_one)
  have hC:=TreeR.mul_pos hthree hup
  have hbind : C*A (qconst threeQuarterQ)=three := by
    unfold C
    rw [mul_assoc,mul_comm u,hu,mul_one]
  refine ⟨C,hC,?_⟩
  intro x hx hp
  refine ⟨angle_le_double_sine x hx hp,?_⟩
  rcases gap_cases x hx with eq|hd
  · rw [at_one x eq,mul_zero]
    have h := ord_square x hx
    rw [eq,one_mul,add_neg_cancel] at h
    have e := r83C_nonneg_square_root_unique (ordinate x) 𝟘 (ord_nonneg x) (TreeR.le_refl _) (by rwa [zero_mul])
    rw [e]
    exact TreeR.le_refl _
  · obtain ⟨n,hn⟩ := absorb hd ((𝟙:F)+𝟙)
    have h := TreeR.lt_of_lt_of_le (above TreeR.zero_lt_one) (hn (s n) (TreeN.le_succ n))
    exact TreeR.le_trans (weight_ge_sine x hx) (weighted_large n x hx hp h C hC hbind)

end CNNA.PaperEWaiting.AngleMetric
