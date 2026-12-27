import Phase3_0261.CL288NativeBinaryPhaseCounter

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary
namespace CNNA.PaperEAngle

local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => c109Half
local notation "S" => r162SqrtSevenReal

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def square (x : Quad) : Quad :=
  (x.1*x.1 + (x.2*x.2)*r162SevenQ, x.1*x.2 + x.1*x.2)

def T (x : Quad) : Quad := qadd (qadd (square x) (square x)) (qconst (-𝟙))

theorem eval_square (x : Quad) : eval (square x) = eval x * eval x := by
  let a := ofQ x.1
  let b := ofQ x.2
  dsimp only [eval,square]
  rw [ofQ_add,ofQ_mul,ofQ_mul,ofQ_mul,ofQ_add,ofQ_mul,← r162SqrtSevenReal_square,
    right_distrib,left_distrib,right_distrib,right_distrib,
    mul_mul_mul_comm b S b S,mul_comm (b*S) a,← mul_assoc a b S,
    add_add_add_comm (a*a),add_comm (b*b*(S*S))]

theorem eval_T (x : Quad) : eval (T x) = eval x*eval x+eval x*eval x+ -𝟙 := by
  rw [T,eval_add,eval_add,eval_square,eval_const,ofQ_neg,ofQ_one]

def betaArg : Quad := (-threeQuarterQ,halfQ)

theorem beta_value : eval betaArg = -ofQ threeQuarterQ + H*S := by
  dsimp only [betaArg,eval]
  rw [ofQ_neg,halfR_agree]

def fold (x : Quad) (a : Q) : Q :=
  letI := decideNonneg x
  if 𝟘 ≤ eval x then halfQ*a else 𝟙 + -(halfQ*a)

def approx : TreeN → Quad → Q
  | [], _ => 𝟘
  | _::n, x => fold x (approx n (T x))

theorem step (n : TreeN) (x : Quad) : approx (s n) x = fold x (approx n (T x)) := rfl

theorem fold_pos (x : Quad) (h : 𝟘 ≤ eval x) (a : Q) : fold x a = halfQ*a := by
  unfold fold
  rw [ite_eq_left h]

theorem fold_neg (x : Quad) (h : ¬ 𝟘 ≤ eval x) (a : Q) : fold x a = 𝟙 + -(halfQ*a) := by
  unfold fold
  rw [ite_eq_right h]

private theorem half_nonneg : 𝟘 ≤ halfQ := eps_nonneg TreeN.one

private theorem scale_range {a : Q} (h : 𝟘 ≤ a ∧ a ≤ 𝟙) :
    𝟘 ≤ halfQ*a ∧ halfQ*a ≤ halfQ := by
  have ha := TOField.mul_le_mul_of_nonneg_left half_nonneg h.2
  rw [mul_one] at ha
  exact ⟨TOField.mul_nonneg half_nonneg h.1,ha⟩

private theorem reflected {a : Q} (h : 𝟘 ≤ a ∧ a ≤ 𝟙) :
    halfQ ≤ 𝟙 + -(halfQ*a) ∧ 𝟙 + -(halfQ*a) ≤ 𝟙 := by
  have hh := scale_range h
  have hl := TOField.add_le_add_left (𝟙:Q) (TOField.neg_le_neg hh.2)
  have he : (𝟙:Q) + -halfQ = halfQ := by rw [← half_double,add_assoc,add_neg_cancel,add_zero]
  rw [he] at hl
  have hr := TOField.add_le_add_left (𝟙:Q) (TOField.neg_le_neg hh.1)
  rw [neg_zero,add_zero] at hr
  exact ⟨hl,hr⟩

theorem approx_range (n : TreeN) (x : Quad) : 𝟘 ≤ approx n x ∧ approx n x ≤ 𝟙 := by
  induction n generalizing x with
  | nil => exact ⟨TOField.le_refl _,TOField.le_of_lt TOField.zero_lt_one⟩
  | cons c n ih =>
    cases c
    change 𝟘 ≤ approx (s n) x ∧ approx (s n) x ≤ 𝟙
    rw [step]
    letI := decideNonneg x
    by_cases h : 𝟘 ≤ eval x
    · rw [fold_pos x h]
      have g := scale_range (ih (T x))
      exact ⟨g.1,TOField.le_trans g.2 (TOField.le_of_lt ff_ew_half_facts.2.2)⟩
    · rw [fold_neg x h]
      have g := reflected (ih (T x))
      exact ⟨TOField.le_trans half_nonneg g.1,g.2⟩

private theorem fold_error (x : Quad) (a b : Q) :
    abs (fold x a + -fold x b) = halfQ*abs (a + -b) := by
  letI := decideNonneg x
  have hh : abs halfQ = halfQ := TOField.abs_of_pos (eps_pos TreeN.one)
  by_cases h : 𝟘 ≤ eval x
  · rw [fold_pos x h,fold_pos x h,← mul_neg,← left_distrib,abs_mul,hh]
  · rw [fold_neg x h,fold_neg x h,neg_add,add_add_add_comm,add_neg_cancel,zero_add,
      ← neg_add,← mul_neg,← left_distrib,abs_neg,abs_mul,hh]

private theorem eps_half (k : TreeN) : halfQ*eps k = eps (s k) := by
  rw [← eps_succ_add k,left_distrib,← right_distrib,half_double,one_mul]

private theorem dyadic (k i j : TreeN) (x : Quad) :
    abs (approx (k+i) x + -approx (k+j) x) ≤ eps k := by
  induction k generalizing x with
  | nil =>
    have hi := approx_range i x
    have hj := approx_range j x
    change abs (approx i x + -approx j x) ≤ eps o
    rw [eps_zero]
    apply TOField.abs_le_of
    · have h := TOField.add_le_add hi.1 (TOField.neg_le_neg hj.2)
      rwa [zero_add] at h
    · have h := TOField.add_le_add hi.2 (TOField.neg_le_neg hj.1)
      rwa [neg_zero,add_zero] at h
  | cons c k ih =>
    cases c
    change abs (approx (s k+i) x + -approx (s k+j) x) ≤ eps (s k)
    rw [TreeN.succ_add,TreeN.succ_add,step,step,fold_error,← eps_half]
    exact TOField.mul_le_mul_of_nonneg_left half_nonneg (ih (T x))

theorem modulus (x : Quad) : IsModulus (fun n => approx n x) (fun k => k) := by
  intro k m n hm hn
  obtain ⟨i,hi⟩ := TreeN.exists_of_le hm
  obtain ⟨j,hj⟩ := TreeN.exists_of_le hn
  rw [hi,hj]
  exact dyadic _ _ _ _

def name (x : Quad) : CSeq Q := ⟨fun n => approx n x, fun k => k,modulus x⟩
def A (x : Quad) : F := mkR (name x)
def beta := A betaArg

theorem close (x : Quad) (n : TreeN) : RClose (ofQ (approx n x)) (A x) (eps n) :=
  TreeR.mkR_close_seq (name x) (TreeN.le_refl n)

private theorem compare {a b : CSeq Q} (h : ∀ n, a.seq n ≤ b.seq n) :
    mkR a ≤ mkR b := by
  show RNonneg (mkR b + -mkR a)
  exact rnonneg_mk (c := addSeq b (negSeq a))
    (seqNonneg_of_eventually_nonneg o fun n _ => sub_nonneg_of_le (h n))

theorem range (x : Quad) : 𝟘 ≤ A x ∧ A x ≤ 𝟙 :=
  ⟨compare (a:=constSeq 𝟘) (b:=name x) (fun n => (approx_range n x).1),
   compare (a:=name x) (b:=constSeq 𝟙) (fun n => (approx_range n x).2)⟩

theorem positive (x : Quad) (h : 𝟘 ≤ eval x) : A x = H*A (T x) := by
  rw [← halfR_agree]
  change mkR (name x) = mkR (mulSeq (constSeq halfQ) (name (T x)))
  apply TreeR.mkR_sound
  intro k
  refine ⟨k,fun n hn => ?_⟩
  change abs (approx n x + -(halfQ*approx n (T x))) ≤ eps k
  rw [← fold_pos x h,← step]
  exact modulus x k n (s n) hn (TreeN.le_trans hn (TreeN.le_succ n))

theorem negative' (x : Quad) (h : ¬ 𝟘 ≤ eval x) : A x = 𝟙 + -(H*A (T x)) := by
  rw [← halfR_agree]
  change mkR (name x) = mkR (addSeq (constSeq 𝟙) (negSeq (mulSeq (constSeq halfQ) (name (T x)))))
  apply TreeR.mkR_sound
  intro k
  refine ⟨k,fun n hn => ?_⟩
  change abs (approx n x + -(𝟙 + -(halfQ*approx n (T x)))) ≤ eps k
  rw [← fold_neg x h,← step]
  exact modulus x k n (s n) hn (TreeN.le_trans hn (TreeN.le_succ n))

theorem negative (x : Quad) (h : eval x < 𝟘) : A x = 𝟙 + -(H*A (T x)) :=
  negative' x (fun e => TreeR.not_lt_of_le e h)


private theorem sq_le {a b : F} (h : a ≤ b) (ha : 𝟘 ≤ a) : a*a ≤ b*b := by
  have hb := TreeR.le_trans ha h
  have hl := TreeR.mul_le_mul_of_nonneg_left ha h
  rw [mul_comm a b] at hl
  exact TreeR.le_trans hl (TreeR.mul_le_mul_of_nonneg_left hb h)

private theorem T_le {x y : Quad} (h : eval x*eval x ≤ eval y*eval y) :
    eval (T x) ≤ eval (T y) := by
  rw [eval_T,eval_T]
  exact TreeR.add_le_add_right _ (TreeR.add_le_add h h)

private theorem nonpos {x : Quad} (h : ¬ 𝟘 ≤ eval x) : eval x ≤ 𝟘 :=
  TreeR.le_of_not_lt (fun e => h (TreeR.le_of_lt e))

theorem approx_antitone (n : TreeN) (x y : Quad) (h : eval x ≤ eval y) :
    approx n y ≤ approx n x := by
  induction n generalizing x y with
  | nil => exact TOField.le_refl _
  | cons c n ih =>
    cases c
    change approx (s n) y ≤ approx (s n) x
    rw [step,step]
    letI := decideNonneg x
    letI := decideNonneg y
    by_cases hx : 𝟘 ≤ eval x
    · have hy := TreeR.le_trans hx h
      rw [fold_pos x hx,fold_pos y hy]
      exact TOField.mul_le_mul_of_nonneg_left half_nonneg (ih _ _ (T_le (sq_le h hx)))
    · by_cases hy : 𝟘 ≤ eval y
      · rw [fold_neg x hx,fold_pos y hy]
        exact TOField.le_trans (scale_range (approx_range n (T y))).2
          (reflected (approx_range n (T x))).1
      · rw [fold_neg x hx,fold_neg y hy]
        have hn := TreeR.neg_le_neg (nonpos hy)
        rw [neg_zero] at hn
        have hh := sq_le (TreeR.neg_le_neg h) hn
        rw [neg_mul_neg,neg_mul_neg] at hh
        exact TOField.add_le_add_left _ (TOField.neg_le_neg
          (TOField.mul_le_mul_of_nonneg_left half_nonneg (ih _ _ (T_le hh))))

theorem antitone (x y : Quad) (h : eval x ≤ eval y) : A y ≤ A x :=
  compare (a:=name y) (b:=name x) fun n => approx_antitone n x y h

theorem same (x y : Quad) (h : eval x = eval y) : A x = A y :=
  TreeR.le_antisymm (antitone y x (by rw [h]; exact TreeR.le_refl _))
    (antitone x y (by rw [h]; exact TreeR.le_refl _))

theorem at_one (x : Quad) (h : eval x = 𝟙) : A x = 𝟘 := by
  have hp : 𝟘 ≤ eval x := by rw [h]; exact TreeR.le_of_lt TreeR.zero_lt_one
  have hh : A (T x) = A x := by
    apply same
    rw [eval_T,h,one_mul,add_assoc,add_neg_cancel,add_zero]
  have h1 := positive x hp
  rw [hh] at h1
  have h2 : A x + A x = A x + 𝟘 := by
    rw [add_zero]
    calc
      _ = H*A x + H*A x := congrArg (fun y : F => y+y) h1
      _ = _ := by rw [← right_distrib,c109_half_double,one_mul]
  exact add_left_cancel h2

theorem at_minus_one (x : Quad) (h : eval x = -𝟙) : A x = 𝟙 := by
  have hp : eval x < 𝟘 := by
    have hh := TreeR.add_lt_add_right (-(𝟙:F)) TreeR.zero_lt_one
    rw [zero_add,add_neg_cancel] at hh
    rwa [h]
  have hh : eval (T x) = 𝟙 := by
    rw [eval_T,h,neg_mul_neg,one_mul,add_assoc,add_neg_cancel,add_zero]
  rw [negative x hp,at_one _ hh,mul_zero,neg_zero,add_zero]

theorem at_zero (x : Quad) (h : eval x = 𝟘) : A x = H := by
  have ht : eval (T x) = -𝟙 := by rw [eval_T,h,zero_mul,zero_add,zero_add]
  rw [positive x (by rw [h]; exact TreeR.le_refl _),at_minus_one _ ht,mul_one]

theorem opposite (x : Quad) : A (qneg x) = 𝟙 + -A x := by
  have sameT : A (T (qneg x)) = A (T x) := by
    apply same
    rw [eval_T,eval_T,eval_neg,neg_mul_neg]
  letI := decideNonneg x
  letI := decideNonneg (qneg x)
  by_cases a : 𝟘 ≤ eval x
  · by_cases b : 𝟘 ≤ eval (qneg x)
    · have h := TreeR.neg_le_neg b
      rw [eval_neg,neg_neg,neg_zero] at h
      have hh := TreeR.le_antisymm h a
      rw [at_zero _ hh,at_zero _ (by rw [eval_neg,hh,neg_zero]),
        ← c109_half_double,add_assoc,add_neg_cancel,add_zero]
    · rw [negative' _ b,sameT,positive x a]
  · have b := TreeR.neg_le_neg (nonpos a)
    rw [neg_zero,← eval_neg] at b
    rw [positive _ b,sameT,negative' x a,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

end CNNA.PaperEAngle
